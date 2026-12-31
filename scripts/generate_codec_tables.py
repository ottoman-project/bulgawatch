#!/usr/bin/env python3
"""Generate BulgaWatch's native AAC, AVC, HEVC and H.266 decoder tables from specification PDFs."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess


AAC_SHA256 = "1a8b8df2adfa2b865e07b5cc008c34f1978077a5019eb229ea676c8abf4ddbeb"
AVC_SHA256 = "647d6bb2f7a62d221cd5e31da9a948e2dde32f9ac008a548f98348c838bd389d"
HEVC_SHA256 = "78b093480e178a2b99d8cb7499934240f359c50c6d09568f8be651bc1151d4d2"
VVC_SHA256 = "ec728a475ffbf741f530bc9bca2422092dc7cbc60ebac5f72807c202c8740f25"


def extract_text(pdf, digest, pdftotext, first_page, last_page, mode="-layout"):
    if hashlib.sha256(pdf.read_bytes()).hexdigest() != digest:
        raise ValueError(f"{pdf}: expected the specification PDF with SHA-256 {digest}")
    command = [pdftotext, mode, "-enc", "UTF-8", "-f", str(first_page),
               "-l", str(last_page), str(pdf), "-"]
    return subprocess.check_output(command).decode()


def extract_tables(pdf, digest, pdftotext, first_page, last_page):
    source = extract_text(pdf, digest, pdftotext, first_page, last_page)
    tables = {}
    body = []
    for line in source.splitlines():
        heading = re.match(r"^\s*Table ([\w.-]+)\s+–", line)
        if heading:
            body = tables.setdefault(heading[1], [])
        else:
            body.append(line)
    return {number: "\n".join(lines) for number, lines in tables.items()}


def array(name, values, scalar="i16", kind="let"):
    values = list(values)
    lower, upper = {"i16": (-32768, 32767), "i8": (-128, 127), "u8": (0, 255)}[scalar]
    if not values or any(not lower <= x <= upper for x in values):
        raise ValueError(f"{name}: expected nonempty {scalar} table")
    lines = [", ".join(map(str, values[i:i + 16])) for i in range(0, len(values), 16)]
    return f"public {kind} {name}: [{scalar}; {len(values)}] = [\n    " + ",\n    ".join(lines) + "\n]\n"


class Trees:
    """Two edges per node. Negative edges encode symbols, zero is an invalid edge."""
    def __init__(self):
        self.nodes = []
        self.roots = []

    def add(self, words):
        root = len(self.nodes)
        self.nodes.extend((0, 0))
        for symbol, bits in sorted(words.items(), key=lambda item: (len(item[1]), item[1])):
            if not 1 <= len(bits) <= 25:
                raise ValueError(f"Codeword does not fit the decoder's unaligned 32-bit window: {bits}")
            node = root
            for i, bit in enumerate(bits):
                slot = node + int(bit)
                edge = self.nodes[slot]
                if i + 1 == len(bits):
                    if edge:
                        raise ValueError(f"Duplicate or ambiguous codeword {bits}")
                    self.nodes[slot] = -1 - symbol
                else:
                    if edge < 0:
                        raise ValueError(f"Existing codeword prefixes {bits}")
                    if edge == 0:
                        self.nodes[slot] = len(self.nodes)
                        self.nodes.extend((0, 0))
                    node = self.nodes[slot]
        self.roots.append(root)
        return len(self.roots) - 1

    def tables(self):
        # The low three bits count consumed bits. The signed high bits hold
        # the leaf, invalid edge or continuation node reached by that prefix.
        prefix = []
        for root in self.roots:
            for word in range(64):
                node = root
                for width in range(1, 7):
                    node = self.nodes[node + ((word >> (6 - width)) & 1)]
                    if node <= 0:
                        break
                prefix.append(node * 8 + width)
        return array("prefix", prefix) + array("nodes", self.nodes)


def numeric_rows(body):
    for line in body.splitlines():
        if re.fullmatch(r"\s*\d+(?:\s+\d+)*\s*", line):
            yield list(map(int, line.split()))


def aac_codebook(body, count):
    words = {}
    triple = r"(\d+)\s+(\d+)\s+([\da-fA-F]+)"
    for line in body.splitlines():
        # Some Poppler versions put the PDF margin marks on the last data row.
        line = re.sub(r"\s+[-`,]{5,}\s*$", "", line)
        if not re.fullmatch(rf"\s*{triple}(?:\s+{triple})?\s*", line):
            continue
        for index, length, code in re.findall(triple, line):
            symbol, size, value = int(index), int(length), int(code, 16)
            if symbol in words or not (0 < size <= 32 and value < 1 << size):
                raise ValueError(f"Invalid Huffman entry {index} {length} {code}")
            words[symbol] = format(value, f"0{size}b")
        if len(words) == count:
            break
    if words.keys() != set(range(count)):
        raise ValueError(f"Incomplete {count}-symbol AAC codebook")
    return words


def aac_bands(body, kind):
    count = int(re.search(rf"num_swb_{kind}_window\s+(\d+)", body)[1])
    endpoint = 128 if kind == "short" else 1024
    offsets = {}
    for row in numeric_rows(body):
        if len(row) not in (2, 3, 4):
            continue
        for index, offset in zip(row[::2], row[1::2]):
            if index in offsets:
                raise ValueError(f"Repeated scalefactor band {index}")
            offsets[index] = offset
        if len(row) == 3:
            offsets[count] = row[-1]
        if len(offsets) == count + 1:
            break
    result = [offsets[i] for i in range(count + 1)]
    if result != sorted(set(result)) or result[0] or result[-1] != endpoint or any(x % 4 for x in result):
        raise ValueError(f"Invalid {kind} scalefactor band boundaries")
    return result


def aac_tables(spec):
    output = "// Generated by scripts/generate_codec_tables.py from ISO/IEC 13818-7:2004(E).\n"
    output += "// Annex A, Tables A.1–A.12. Book 0 codes scalefactors, books 1–11 code spectral data.\n"
    trees = Trees()
    counts = (121, 81, 81, 81, 81, 81, 81, 64, 64, 169, 169, 289)
    for i, count in enumerate(counts, 1):
        trees.add(aac_codebook(spec[f"A.{i}"], count))
    output += trees.tables()
    output += "// Tables 45–57 specify scalefactor bands. Tables 33 and 38 specify TNS limits and rate mapping.\n"
    rates = [96000, 88200, 64000, 48000, 44100, 32000, 24000, 22050, 16000, 12000, 11025, 8000]
    tns = {row[0]: row[1:3] for row in numeric_rows(spec["33"]) if len(row) == 5}
    if set(tns) != set(rates) or not re.search(r"9391\s*>\s*f\s+8000", spec["38"]):
        raise ValueError("Missing AAC sampling-frequency mapping")
    rates.append(8000)  # The MPEG-4 7350 Hz frequency index maps to 8 kHz in Table 38.
    for kind, tables, column in [
        ("short", [57, 57, 55, 46, 46, 46, 53, 53, 51, 51, 51, 49, 49], 1),
        ("long", [56, 56, 54, 45, 45, 47, 52, 52, 50, 50, 50, 48, 48], 0),
    ]:
        offsets, starts, band_counts = [], {}, {}
        for number in sorted(set(tables)):
            bands = aac_bands(spec[str(number)], kind)
            starts[number] = len(offsets)
            band_counts[number] = len(bands) - 1
            offsets.extend(bands)
        output += array(kind + "_offsets", offsets)
        output += array(kind + "_start", (starts[n] for n in tables))
        output += array(kind + "_count", (band_counts[n] for n in tables))
        output += array(kind + "_tns_limit", (tns[rate][column] for rate in rates))
    return output


def avc_codebooks(spec, number, counts):
    body = spec[number]
    if number == "9-9":
        body = body.split("(b) Chroma")[0]
    columns = [{} for _ in counts]
    for line in body.splitlines():
        cells = re.split(r"\s{2,}", line.strip())
        if not cells[0].isdecimal():
            continue
        symbol = int(cells.pop(0))
        if number == "9-5":
            if not cells or not cells[0].isdecimal():
                continue
            symbol += 4 * int(cells.pop(0))
        if not cells or not all(re.fullmatch(r"[01 ]+|-", c) for c in cells):
            continue
        # In Table 9-10 the first unavailable entry in row 8 is blank in the PDF.
        if number == "9-10" and symbol == 8 and len(cells) == 6:
            cells.insert(0, "-")
        if len(cells) != len(counts):
            raise ValueError(f"Column count in Table {number}: {line}")
        for column, cell in zip(columns, cells):
            if cell != "-":
                if symbol in column:
                    raise ValueError(f"Duplicate AVC symbol {symbol}")
                column[symbol] = cell.replace(" ", "")
        if all(len(column) == expected for column, expected in zip(columns, counts)):
            break
    for index, (column, expected) in enumerate(zip(columns, counts)):
        valid = set(range(expected))
        if number == "9-5":
            max_coeff = [16, 16, 16, 16, 4, 8][index]
            valid = {4 * total + ones for total in range(max_coeff + 1) for ones in range(min(total, 3) + 1)}
        if column.keys() != valid:
            raise ValueError(f"Table {number} column {index}: missing or extra symbols {sorted(column.keys() ^ valid)}")
    return columns


def cabac_init(spec):
    # Only progressive 4:2:0 I/P/B context indices are consumed here (Table 9-11).
    params = [[None] * 436 for _ in range(4)]
    for number, start, count in [(12, 0, 11), (13, 11, 13), (15, 40, 14), (16, 54, 9), (17, 60, 10)]:
        rows = re.findall(r"^[ \t]*(?:(I slices|[012])[ \t]+)?([mn])[ \t]+([\dna \t-]+)$",
                          spec[f"9-{number}"].replace("−", "-"), re.M)
        group = 0
        for label, coordinate, row in rows:
            if coordinate == "m":
                group = int(label) + 1 if label.isdigit() else 0
                slopes = row.split()[:count]
            else:
                for i, (m, n) in enumerate(zip(slopes, row.split()[:count], strict=True)):
                    if m == "na" and n == "na":
                        continue
                    for mode in (range(4) if number in (12, 17) else [group]):
                        params[mode][399+i-6 if number == 16 and i >= 6 else start+i] = (int(m), int(n))
    # Table 9-14 wraps some signed m values over several lines within their
    # printed columns. Use the numbered header to reunite each column.
    table = spec["9-14"].replace("−", "-")
    header = next(line for line in table.splitlines() if line.split() == list(map(str, range(24, 40))))
    centers = [m.start() + 0.5 for m in re.finditer(r"\d+", header)]
    rows = re.finditer(r"^([012])[ \t]+m([^\n]*\n[^\n]*\n[^\n]*)\n\s*n[ \t]+([\d \t]+)$", table, re.M)
    for row in rows:
        label, slopes, intercepts = row.groups()
        start = row.start(2)
        lines = slopes.splitlines()
        lines[0] = " " * (start - table.rfind("\n", 0, start) - 1) + lines[0]
        values = [""] * 16
        for line in lines:
            for m in re.finditer(r"-?\d+", line):
                center = (m.start() + m.end() - 1) / 2
                col = min(range(16), key=lambda i: abs(center - centers[i]))
                values[col] += m[0]
        for i, (m, n) in enumerate(zip(values, intercepts.split(), strict=True)):
            params[int(label)+1][24+i] = int(m), int(n)
    for number in (18, 19, 20, 21, 24):
        for line in spec[f"9-{number}"].replace("−", "-").splitlines():
            if not re.fullmatch(r"[\s\d-]+", line):
                continue
            row = list(map(int, line.split()))
            if len(row) not in (9, 18):
                continue
            for at in range(0, len(row), 9):
                index = row[at]
                if index >= 436:
                    continue
                for mode in range(4):
                    if params[mode][index] is not None:
                        raise ValueError(f"Duplicate CABAC initialization row {index}")
                    params[mode][index] = tuple(row[at+1+2*mode:at+3+2*mode])
    for mode, values in enumerate(params):
        unused = set(range(11, 60)) if mode == 0 else set()
        unused.update(range(276, 399))
        if {i for i, pair in enumerate(values) if pair is None} != unused:
            raise ValueError(f"Missing CABAC initialization values for mode {mode}")
    return array("cabac_init", (v for group in params for pair in group[:276]+group[399:] for v in (pair or (0, 0))))


def cabac_arithmetic(spec):
    ranges = {}
    for row in numeric_rows(spec["9-44"]):
        if len(row) == 10:
            for index in (0, 5):
                ranges[row[index]] = row[index+1:index+5]
    if ranges.keys() != set(range(64)) or any(not 2 <= v < 256 for row in ranges.values() for v in row):
        raise ValueError("Invalid CABAC LPS range table")
    output = "// Generated by scripts/generate_codec_tables.py from ITU-T H.264 (08/2024), Tables 9-44 and 9-45.\n"
    output += array("lps_range", (v for i in range(64) for v in ranges[i]), "u8")
    transitions = {}
    for key, label in [("next_lps", "transIdxLPS"), ("next_mps", "transIdxMPS")]:
        rows = re.findall(rf"^\s*{label}[ \t]+([\d \t]+)$", spec["9-45"], re.M)
        values = [int(x) for row in rows for x in row.split()]
        if len(values) != 64 or any(x < 0 or x >= 64 for x in values):
            raise ValueError(f"Invalid CABAC transition table {label}")
        transitions[key] = values
    # A context byte stores (pStateIdx << 1) | valMPS. Only an LPS in
    # state zero flips valMPS (H.264 9.3.3.2.1).
    after = []
    for state in range(128):
        index, mps = divmod(state, 2)
        after.extend((2 * transitions["next_mps"][index] + mps,
                      2 * transitions["next_lps"][index] + (mps ^ (index == 0))))
    output += "// Index by twice the context byte plus zero for MPS or one for LPS.\n"
    return output + array("next_state", after, "u8")


def avc_tables(spec):
    output = "// Generated by scripts/generate_codec_tables.py from ITU-T H.264 (08/2024), V15.\n"
    output += "// Tables 9-5 and 9-7–9-10 define the CAVLC codewords.\n"
    trees = Trees()
    coeff = avc_codebooks(spec, "9-5", [62, 62, 62, 62, 14, 30])
    output += array("coeff_token", map(trees.add, coeff[:4]))
    output += array("chroma_dc_coeff_token", [trees.add(coeff[4])])
    zeros = avc_codebooks(spec, "9-7", range(16, 9, -1)) + avc_codebooks(spec, "9-8", range(9, 1, -1))
    output += array("total_zeros", map(trees.add, zeros))
    zeros = avc_codebooks(spec, "9-9", [4, 3, 2])
    output += array("chroma_dc_total_zeros", map(trees.add, zeros))
    runs = avc_codebooks(spec, "9-10", [2, 3, 4, 5, 6, 7, 15])
    output += array("run", map(trees.add, runs)) + trees.tables()

    output += "// Tables 8-16 and 8-17. Boundary strength zero bypasses filtering.\n"
    for key, label in [("alpha", ""), ("beta", "")]:
        rows = [line.split()[1:] for line in spec["8-16"].splitlines() if line.startswith(label)]
        if list(map(len, rows)) != [26, 26]:
            raise ValueError(f"Missing deblocking {key} thresholds")
        output += array(key, (int(x) for row in rows for x in row))
    strength_rows = []
    for strength in range(1, 4):
        rows = re.findall(rf"^\s*bS = {strength}[ \t]+([\d \t]+)$", spec["8-17"], re.M)
        values = [int(x) for row in rows for x in row.split()]
        if len(values) != 52:
            raise ValueError(f"Missing thresholds for boundary strength {strength}")
        strength_rows.append(values)
    output += array("tc0", (x for row in zip([0] * 52, *strength_rows) for x in row))

    output += "// Table 9-4(a) specifies coded_block_pattern. Table 8-15 specifies chroma QP.\n"
    rows = [row for row in numeric_rows(spec["9-4"].split("(b)")[0]) if len(row) == 3]
    if [row[0] for row in rows] != list(range(48)):
        raise ValueError("Incomplete coded_block_pattern mapping")
    output += array("intra_cbp", (row[1] for row in rows)) + array("inter_cbp", (row[2] for row in rows))
    # In Table 8-15 each 2-digit number occupies two lines of the same printed column.
    digits = [line.split()[-22:] for line in spec["8-15"].splitlines()
              if re.search(r"(?:[ \t]+\d){22}\s*$", line)][:4]
    inputs, outputs = [[int(a + b) for a, b in zip(top, bottom)] for top, bottom in zip(digits[::2], digits[1::2])]
    if inputs != list(range(30, 52)) or len(outputs) != 22:
        raise ValueError("Invalid chroma quantizer columns")
    output += array("chroma_qp", [*range(30), *outputs])
    scans = re.findall(r"^[ \t]*zig-zag[ \t]+([c0-7 \t]+)$", spec["8-14"], re.M)
    scan = [8*int(y)+int(x) for row in scans for y, x in re.findall(r"c([0-7])([0-7])", row)]
    if sorted(scan) != list(range(64)):
        raise ValueError("Incomplete progressive 8x8 coefficient scan")
    output += "// Tables 8-13, 8-14 and 9-43, progressive blocks.\n"
    scan4 = [4*int(y)+int(x) for row in re.findall(r"^[ \t]*zig-zag[ \t]+([c0-3 \t]+)$", spec["8-13"], re.M)
             for y, x in re.findall(r"c([0-3])([0-3])", row)]
    if sorted(scan4) != list(range(16)):
        raise ValueError("Incomplete progressive 4x4 coefficient scan")
    output += array("scan4", scan4) + array("scan8", scan)
    output += "// Tables 7-3 and 7-4, default scaling lists in scan order.\n"
    for size, number in [(4, "7-3"), (8, "7-4")]:
        for mode in ("Intra", "Inter"):
            rows = re.findall(rf"Default_{size}x{size}_{mode}\[ idx \][ \t]+([\d \t]+)$", spec[number], re.M)
            values = [int(v) for row in rows for v in row.split()]
            if len(values) != size**2:
                raise ValueError(f"Incomplete default {size}x{size} {mode} scaling list")
            output += array(f"scale{size}_{mode.lower()}", values)
    contexts = {}
    for row in numeric_rows(spec["9-43"]):
        if len(row) in (4, 8):
            for i in range(0, len(row), 4):
                contexts[row[i]] = row[i+1:i+4]
    if sorted(contexts) != list(range(63)):
        raise ValueError("Incomplete 8x8 significance contexts")
    return output + array("sig8", (contexts[i][0] for i in range(63))) + array("last8", (contexts[i][2] for i in range(63)))


def hevc_tables(text):
    output = "// Generated from ITU-T H.265 (01/2026), clauses 8.6.4 and 9.3.2.2.\n"
    contexts = [[], [], []]
    groups = [(5, "sao_merge", 1), (6, "sao_type", 1), (7, "split_cu", 3), (8, "bypass_cu", 1),
              (11, "part", 4), (12, "prev_mode", 1), (13, "chroma_mode", 1), (20, "split_tu", 3),
              (21, "cbf_y", 2), (22, "cbf_c", 4), (24, "delta_qp", 2), (25, "skip_tu", 2),
              (26, "last_x", 18), (27, "last_y", 18), (28, "coded_group", 4), (29, "significant", 42),
              (30, "greater_one", 24), (31, "greater_two", 6), (9, "skip_cu", 3), (10, "pred_mode", 1),
              (14, "root_cbf", 1), (15, "merge", 1), (16, "merge_idx", 1), (19, "mvp", 1), (23, "mvd", 2), (18, "ref_idx", 2),
              (17, "inter_pred", 5)]
    for number, name, count in groups:
        section = re.search(rf"(?ms)^\s*Table 9-{number} – Values of initValue.*?(?=^\s*Table 9-)", text)[0]
        values = [int(v) for row in re.findall(r"(?m)^\s*initValue[ \t]+([0-9 \t]+)$", section) for v in row.split()]
        output += f"public let {name}: Int = {len(contexts[0])}\n"
        for kind, column in enumerate(contexts):
            if number == 11:
                indices = (0, None, None, None) if kind == 0 else range(1+(kind-1)*4, 1+kind*4)
            elif number == 25:
                indices = (kind, 3+kind)
            elif number in (9, 10, 14, 15, 16, 17, 18, 19, 23):
                indices = [None]*count if kind == 0 else range((kind-1)*count, kind*count)
            else:
                indices = range(kind*count, (kind+1)*count)
            column.extend(154 if i is None else values[i] for i in indices)
    count = len(contexts[0])
    output += f"public typealias States = [u8;{count}]\npublic let empty_states: States = [u8(0);{count}]\n"
    output += array("init_values", (v for column in contexts for v in column), "u8")
    halves = []
    for label in ("transMatrixCol0to15", "transMatrixCol16to31"):
        section = text.split(label + " =", 1)[1].replace("−", "-")
        section = re.split(r"(?m)^[ \t]*\},?[ \t]*$", section, maxsplit=1)[0]
        rows = re.findall(r"\{\s*((?:-?\d+[ \t]+){15}-?\d+)\s*\}", section)
        if len(rows) != 32:
            raise ValueError(f"Incomplete HEVC transform {label}")
        halves.append([list(map(int, row.split())) for row in rows])
    # The PDF prints each frequency row in two halves. Store output sample
    # first so each dot product indexes a single contiguous matrix row.
    matrix = [halves[x//16][k][x%16] for x in range(32) for k in range(32)]
    return output + array("inverse_cosine", matrix)


VVC_CONTEXTS = [
    (52, "alf_ctb", 9, 1), (53, "alf_use_aps", 1, 1), (54, "alf_cc_cb", 3, 1), (55, "alf_cc_cr", 3, 1), (56, "alf_alternative", 2, 1),
    (57, "sao_merge", 1, 1), (58, "sao_type", 1, 1), (59, "split_cu", 9, 1), (60, "split_qt", 6, 1), (61, "split_vertical", 5, 1),
    (62, "split_binary", 4, 1), (63, "non_inter", 2, 0), (64, "skip_cu", 3, 1), (65, "ibc", 3, 1), (66, "pred_mode", 2, 0),
    (69, "bdpcm_luma", 1, 1), (70, "bdpcm_luma_dir", 1, 1), (71, "mip", 4, 1), (72, "ref_line", 2, 1), (73, "isp_mode", 1, 1),
    (74, "isp_split", 1, 1), (75, "mpm", 1, 1), (76, "not_planar", 2, 1), (77, "bdpcm_chroma", 1, 1), (78, "bdpcm_chroma_dir", 1, 1),
    (79, "cclm", 1, 1), (80, "cclm_index", 1, 1), (81, "chroma_mode", 1, 1), (82, "merge", 1, 1), (83, "inter_pred", 6, 0),
    (84, "affine", 3, 0), (85, "affine_type", 1, 0), (86, "symmetric", 1, 0), (87, "ref_idx", 2, 0), (88, "mvp", 1, 1),
    (89, "amvr", 2, 0), (90, "amvr_precision", 3, 1), (91, "bcw", 1, 0), (92, "coded_cu", 1, 1), (93, "sbt", 2, 0),
    (94, "sbt_quad", 1, 0), (95, "sbt_horizontal", 3, 0), (96, "sbt_position", 1, 0), (97, "lfnst", 3, 1), (98, "mts", 4, 1),
    (102, "regular_merge", 2, 0), (103, "mmvd", 1, 0), (104, "mmvd_candidate", 1, 0), (105, "mmvd_distance", 1, 0), (106, "ciip", 1, 0),
    (107, "subblock_merge", 3, 0), (108, "subblock_merge_index", 1, 0), (109, "merge_index", 1, 1), (110, "mvd_greater0", 1, 1),
    (111, "mvd_greater1", 1, 1), (112, "coded_y", 4, 1), (113, "coded_cb", 2, 1), (114, "coded_cr", 3, 1), (115, "delta_qp", 2, 1),
    (116, "chroma_offset", 1, 1), (117, "chroma_offset_index", 1, 1), (118, "transform_skip", 2, 1), (119, "joint_chroma", 3, 1),
    (120, "last_x", 23, 1), (121, "last_y", 23, 1), (122, "coded_group", 7, 1), (123, "significant", 63, 1), (124, "parity", 33, 1),
    (125, "greater", 72, 1), (126, "sign", 6, 1)]


def vvc_contexts(text):
    rows, number, waiting = {}, None, None
    for line in text.splitlines():
        if heading := re.search(r"Table (\d+) – Specification of initValue", line):
            number, waiting = int(heading[1]), None
        elif number is None:
            continue
        elif row := re.match(r"\s*(initValue|shiftIdx)\b(.*)", line):
            values = [int(v) for v in row[2].split()]
            rows.setdefault((number, row[1]), []).extend(values)
            # The numbers are sometimes printed below their label.
            waiting = None if values else row[1]
        elif waiting and re.fullmatch(r"\s*\d+[\s\d]*", line):
            rows[number, waiting].extend(int(v) for v in line.split())
            waiting = None
    # Table 126 prints contexts 6 to 17 above the labels, in three rows of twelve.
    section = text[text.rindex("Table 126 – Specification of initValue"):]
    upper = [[int(v) for v in re.findall(r"\d+", row)[-12:]] for row in section.splitlines() if len(re.findall(r"\b\d+\b", row)) >= 12][:3]
    if upper[0] != list(range(6, 18)):
        raise ValueError("Table 126 has another layout")
    rows[126, "initValue"] += upper[1]
    rows[126, "shiftIdx"] += upper[2]
    output, first = "", 0
    columns = {"initValue": [[], [], []], "shiftIdx": [[], [], []]}
    for number, name, count, intra in VVC_CONTEXTS:
        for label, kinds in columns.items():
            values = rows[number, label]
            if len(values) != count*(2+intra):
                raise ValueError(f"Table {number}: {len(values)} values for {name}")
            if not intra:
                values = [0]*count+values
            for kind, column in enumerate(kinds):
                column.extend(values[kind*count:(kind+1)*count])
        output += f"public let {name}: Int = {first}\n"
        first += count
    output += f"public let contexts: Int = {first}\n"
    output += array("init_values", (v for column in columns["initValue"] for v in column), "u8")
    return output + array("init_shifts", (v for column in columns["shiftIdx"] for v in column), "u8")


def braced(text, start, width):
    depth, begin = 0, text.index("{", start)
    for end in range(begin, len(text)):
        depth += (text[end] == "{") - (text[end] == "}")
        if depth == 0:
            break
    # Page breaks leave equation numbers between the rows.
    rows = [[int(v) for v in re.findall(r"-?\d+", row)] for row in re.findall(r"\{([^{}]*)\}", text[begin+1:end])]
    if any(len(row) != width for row in rows):
        raise ValueError(f"Expected rows of {width} numbers: {[len(row) for row in rows]}")
    return rows


def vvc_tables(layout, text):
    """Use reading order for matrices because pdftotext layout mode shifts some columns."""
    text = text.replace("−", "-")
    text = "\n".join(line for line in text.splitlines() if "Rec. ITU-T H.266" not in line)
    output = "// Generated from ITU-T H.266 (01/2026), clauses 7.4.3.18, 8.4.5.2.3, 8.7.4 and 9.3.2.2.\n"
    output += vvc_contexts(layout)

    def shaped(name, rows, height, scalar, kind="let"):
        if len(rows) != height:
            raise ValueError(f"{name}: {len(rows)} rows, expected {height}")
        return array(name, (v for row in rows for v in row), scalar, kind)

    def every(label, first, last):
        section = text[text.index(first):text.index(last)]
        base = text.index(first)
        return [base+m.end() for m in re.finditer(label, section)]

    # Rows are basis functions, columns are output samples. The other half of
    # the 64-point rows follows from their symmetry.
    first = "The transformation matrix transMatrix is derived based on trType"
    at = every(r"transMatrix(?:Col\d+to\d+)?(?:\[ m \]\[ n \])? =(?=[\s()\d]*\{)", first, "Residual modification process for blocks using colour space conversion")
    if len(at) != 12:
        raise ValueError(f"Expected 12 transform matrices, not {len(at)}")
    halves = [braced(text, at[0], 16), braced(text, at[1], 16)]
    output += "// Basis functions by output sample.\n"
    output += shaped("cosine64", [a+b for a, b in zip(*halves, strict=True)], 64, "i8", "const")
    for family, k in (("sine", 2), ("cosine_eight", 7)):
        for i, size in enumerate((4, 8, 16)):
            output += shaped(f"{family}{size}", braced(text, at[k+i], size), size, "i8", "const")
        halves = [braced(text, at[k+3], 16), braced(text, at[k+4], 16)]
        output += shaped(f"{family}32", [a+b for a, b in zip(*halves, strict=True)], 16, "i8", "const")

    at = every(r"lowFreqTransMatrix(?:Col\d+to\d+)?(?:\[ m \]\[ n \])? =(?=[\s()\d]*\{)", "The transformation matrix lowFreqTransMatrix is derived", first)
    if len(at) != 8+8*3:
        raise ValueError(f"Expected 32 secondary transform matrices, not {len(at)}")
    output += "// Secondary transforms: set, index, coefficient, output.\n"
    output += shaped("lfnst16", [row for p in at[:8] for row in braced(text, p, 16)], 128, "i8")
    rows = []
    for k in range(8, 32, 3):
        rows += [a+b+c for a, b, c in zip(*(braced(text, p, 16) for p in at[k:k+3]), strict=True)]
    output += shaped("lfnst48", rows, 128, "i8")

    at = every(r"mWeight\[ x \]\[ y \] =(?=[\s()\d]*\{)", "The MIP weight matrix mWeight[ x ][ y ] is derived", "Specification of intraHorVerDistThres")
    if len(at) != 16+8+6:
        raise ValueError(f"Expected 30 matrix intra weights, not {len(at)}")
    output += "// Matrix intra weights: mode, output, input.\n"
    for name, begin, count, width, height in (("mip4", 0, 16, 4, 16), ("mip8", 16, 8, 8, 16), ("mip16", 24, 6, 7, 64)):
        output += shaped(name, [row for p in at[begin:begin+count] for row in braced(text, p, width)], count*height, "u8")

    filters = zip(*braced(text, text.index("AlfFixFiltCoeff[ ][ ] ="), 64), strict=True)
    output += "// Fixed adaptive loop filters, and the filter of each class in each set.\n" + shaped("alf_fixed", list(filters), 64, "i8")
    return output + shaped("alf_classes", braced(text, text.index("AlfClassToFiltMap[ ][ ] ="), 16), 25, "u8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aac-spec", type=Path, required=True, help="ISO/IEC 13818-7:2004(E) PDF")
    parser.add_argument("--avc-spec", type=Path, required=True, help="ITU-T H.264 (08/2024) PDF")
    parser.add_argument("--pdftotext", default="pdftotext", help="Poppler pdftotext executable")
    parser.add_argument("--check", action="store_true", help="verify generated files byte for byte")
    parser.add_argument("--hevc-spec", type=Path, help="ITU-T H.265 (01/2026) PDF")
    parser.add_argument("--vvc-spec", type=Path, help="ITU-T H.266 (01/2026) PDF")
    args = parser.parse_args()
    codecs = Path(__file__).resolve().parents[1] / "src/codecs"
    avc = extract_tables(args.avc_spec, AVC_SHA256, args.pdftotext, 194, 304)
    avc.update(extract_tables(args.avc_spec, AVC_SHA256, args.pdftotext, 103, 104))
    files = {
        "aac/aac_tables.yugo": aac_tables(extract_tables(args.aac_spec, AAC_SHA256, args.pdftotext, 41, 140)),
        "avc/avc_tables.yugo": avc_tables(avc) + "// Tables 9-12 to 9-21 and 9-24, progressive I/P/B context initialization.\n" + cabac_init(avc),
        "common/cabac_tables.yugo": cabac_arithmetic(avc),
    }
    if args.hevc_spec:
        files["hevc/hevc_tables.yugo"] = hevc_tables(extract_text(args.hevc_spec, HEVC_SHA256, args.pdftotext, 198, 232))
    if args.vvc_spec:
        files["vvc/vvc_tables.yugo"] = vvc_tables(*(extract_text(args.vvc_spec, VVC_SHA256, args.pdftotext, 120, 480, mode) for mode in ("-layout", "-raw")))
    for name, contents in files.items():
        path = codecs / name
        if args.check:
            if path.read_bytes() != contents.encode():
                raise SystemExit(f"Generated table differs: {path}")
        else:
            path.write_bytes(contents.encode())


if __name__ == "__main__":
    main()
