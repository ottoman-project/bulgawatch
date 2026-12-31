"""Extract numeric tables from the AV1 specification source, version 1.0.0 with errata 1.

The input is the archive of the specification's v1.0.0-errata1 Git tag:
https://codeload.github.com/AOMediaCodec/av1-spec/tar.gz/refs/tags/v1.0.0-errata1
"""
import argparse
import hashlib
from math import prod
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parents[1]
# Digests of the Markdown chapters. The archive's own bytes can change when
# GitHub recompresses it.
CHAPTERS = {
    "06.bitstream.syntax.md": "3e05cb1ab7ffa45d0d9e32ceb59540ee82220529ea3e130cbe914b2b01194af7",
    "08.decoding.process.md": "e05c29caed9df57de8e93bb49770f13cd83cb62fc7094690e28f629b75f99804",
    "09.parsing.process.md": "f77c56bc48b3c2dd7a67af275662a0f403559692ed41020349406ea5cfa71bd6",
    "10.additional.tables.md": "9d9a54994541adbd61e83f9af95aad818ea8e5608d090a9553d2178bbef52998",
}
BLOCKS = """4X4 4X8 8X4 8X8 8X16 16X8 16X16 16X32 32X16 32X32 32X64 64X32 64X64
    64X128 128X64 128X128 4X16 16X4 8X32 32X8 16X64 64X16""".split()
TRANSFORMS = """4X4 8X8 16X16 32X32 64X64 4X8 8X4 8X16 16X8 16X32 32X16 32X64 64X32
    4X16 16X4 8X32 32X8 16X64 64X16""".split()
SYMBOLS = {f"BLOCK_{n}": i for i, n in enumerate(BLOCKS)} | {"BLOCK_INVALID": 22}
SYMBOLS |= {f"TX_{n}": i for i, n in enumerate(TRANSFORMS)}
SYMBOLS |= {n: i for i, n in enumerate("""DCT_DCT ADST_DCT DCT_ADST ADST_ADST FLIPADST_DCT
    DCT_FLIPADST FLIPADST_FLIPADST ADST_FLIPADST FLIPADST_ADST IDTX V_DCT H_DCT V_ADST
    H_ADST V_FLIPADST H_FLIPADST""".split())}
SYMBOLS |= {n: i for i, n in enumerate("""WEDGE_HORIZONTAL WEDGE_VERTICAL WEDGE_OBLIQUE27
    WEDGE_OBLIQUE63 WEDGE_OBLIQUE117 WEDGE_OBLIQUE153""".split())}
SYMBOLS |= {"MAX_FRAME_DISTANCE": 31}

CDFS = [
    ("Intra_Frame_Y_Mode", 13, 1), ("Y_Mode", 13, 1), ("Uv_Mode_Cfl_Not_Allowed", 13, 1),
    ("Uv_Mode_Cfl_Allowed", 14, 1), ("Angle_Delta", 7, 1), ("Intrabc", 2, 1),
    ("Partition_W8", 4, 1), ("Partition_W16", 10, 1), ("Partition_W32", 10, 1),
    ("Partition_W64", 10, 1), ("Partition_W128", 8, 1), ("Segment_Id", 8, 1),
    ("Segment_Id_Predicted", 2, 1), ("Tx_8x8", 2, 1), ("Tx_16x16", 3, 1), ("Tx_32x32", 3, 1),
    ("Tx_64x64", 3, 1), ("Txfm_Split", 2, 1), ("Filter_Intra_Mode", 5, 1),
    ("Filter_Intra", 2, 1), ("Interp_Filter", 3, 1), ("Motion_Mode", 3, 1), ("New_Mv", 2, 1),
    ("Zero_Mv", 2, 1), ("Ref_Mv", 2, 1), ("Compound_Mode", 8, 1), ("Drl_Mode", 2, 1),
    ("Is_Inter", 2, 1), ("Comp_Mode", 2, 1), ("Skip_Mode", 2, 1), ("Skip", 2, 1),
    ("Comp_Ref", 2, 1), ("Comp_Bwd_Ref", 2, 1), ("Single_Ref", 2, 1),
    ("Mv_Joint", 4, 2), ("Mv_Class", 11, 2), ("Mv_Class0_Bit", 2, 4), ("Mv_Fr", 4, 2),
    ("Mv_Class0_Fr", 4, 2), ("Mv_Class0_Hp", 2, 4), ("Mv_Sign", 2, 4), ("Mv_Bit", 2, 4),
    ("Mv_Hp", 2, 4), ("Palette_Y_Mode", 2, 1), ("Palette_Uv_Mode", 2, 1),
    ("Palette_Y_Size", 7, 1), ("Palette_Uv_Size", 7, 1),
    *((f"Palette_Size_{n}_{p}_Color", n, 1) for p in ("Y", "Uv") for n in range(2, 9)),
    ("Delta_Q", 4, 1), ("Delta_Lf", 4, 5),
    ("Intra_Tx_Type_Set1", 7, 1), ("Intra_Tx_Type_Set2", 5, 1), ("Inter_Tx_Type_Set1", 16, 1),
    ("Inter_Tx_Type_Set2", 12, 1), ("Inter_Tx_Type_Set3", 2, 1), ("Use_Obmc", 2, 1),
    ("Inter_Intra", 2, 1), ("Comp_Ref_Type", 2, 1), ("Cfl_Sign", 8, 1), ("Uni_Comp_Ref", 2, 1),
    ("Wedge_Inter_Intra", 2, 1), ("Comp_Group_Idx", 2, 1), ("Compound_Idx", 2, 1),
    ("Compound_Type", 2, 1), ("Inter_Intra_Mode", 4, 1), ("Wedge_Index", 16, 1),
    ("Cfl_Alpha", 16, 1), ("Use_Wiener", 2, 1), ("Use_Sgrproj", 2, 1), ("Restoration_Type", 3, 1),
]
COEFFICIENTS = [
    ("Txb_Skip", 2), ("Eob_Pt_16", 5), ("Eob_Pt_32", 6), ("Eob_Pt_64", 7), ("Eob_Pt_128", 8),
    ("Eob_Pt_256", 9), ("Eob_Pt_512", 10), ("Eob_Pt_1024", 11), ("Eob_Extra", 2), ("Dc_Sign", 2),
    ("Coeff_Base_Eob", 3), ("Coeff_Base", 4), ("Coeff_Br", 4),
]
TABLES = {
    "Subsampled_Size": 88, "Div_Mult": 32, "Subpel_Filters": 768, "Warped_Filters": 1544,
    "Div_Lut": 257, "Wedge_Master_Oblique_Odd": 64, "Wedge_Master_Oblique_Even": 64,
    "Wedge_Master_Vertical": 64, "Wedge_Codebook": 144, "Ii_Weights_1d": 128,
    "Quant_Dist_Weight": 8, "Quant_Dist_Lookup": 8, "Dc_Qlookup": 768, "Ac_Qlookup": 768,
    "Cos128_Lookup": 65, "Transform_Row_Shift": 19, "Cdef_Uv_Dir": 32,
    "Cdef_Directions": 32, "Upscale_Filter": 512, "Sgr_Params": 64,
    "Coeff_Base_Ctx_Offset": 475, "Mi_Width_Log2": 22, "Mi_Height_Log2": 22, "Size_Group": 22,
    "Max_Tx_Size_Rect": 22, "Max_Tx_Depth": 22, "Partition_Subsize": 220, "Split_Tx_Size": 19,
    "Mode_To_Txfm": 14, "Palette_Color_Context": 9, "Sm_Weights_Tx_4x4": 4,
    "Sm_Weights_Tx_8x8": 8, "Sm_Weights_Tx_16x16": 16, "Sm_Weights_Tx_32x32": 32,
    "Sm_Weights_Tx_64x64": 64, "Mode_To_Angle": 13, "Dr_Intra_Derivative": 90,
    "Intra_Filter_Taps": 280, "Tx_Size_Sqr": 19, "Tx_Size_Sqr_Up": 19, "Tx_Width_Log2": 19,
    "Tx_Height_Log2": 19, "Wedge_Bits": 22, "Adjusted_Tx_Size": 19, "Gaussian_Sequence": 2048,
}


class Source:
    def __init__(self, text):
        self.text = re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S)

    def values(self, name, size=None):
        match = re.search(r"(?m)^\s*(?:const\s+)?" + name + r"\s*(?:\[[^\]=]*\]\s*)+=\s*\{", self.text)
        if not match:
            if size is None:
                return None
            raise ValueError(f"missing table {name}")
        depth, at = 1, match.end()
        while depth:
            depth += {"{": 1, "}": -1}.get(self.text[at], 0)
            at += 1
        body = re.sub(r"-\s+(?=\d)", "-", self.text[match.end():at-1])
        out = []
        for item in re.split(r"[\s{},]*[{},][\s{},]*", body.strip(" \n\t{},")):
            for word in re.split(r"(?<![*])\s+(?![*])", item.strip()):
                if word:
                    out.append(prod(SYMBOLS[x] if x in SYMBOLS else int(x)
                                    for x in re.split(r"\s*\*\s*", word)))
        if size is not None and len(out) != size:
            raise ValueError(f"{name}: expected {size}, found {len(out)}")
        return out


def stride(symbols):
    return next(n for n in (2, 4, 8, 16) if n >= symbols)


def invert(name, values, symbols):
    """Store 32768-cdf. The final entry is always zero, so it holds the count."""
    out = []
    if len(values) % (symbols+1):
        raise ValueError(f"{name}: {len(values)} entries do not divide into {symbols} symbols")
    for i in range(0, len(values), symbols+1):
        row = values[i:i+symbols+1]
        if row[-1] != 0 or row[-2] != 32768 or sorted(row[:-1]) != row[:-1]:
            raise ValueError(f"{name}: malformed distribution {row}")
        out += [32768-x for x in row[:symbols]] + [0]*(stride(symbols)-symbols)
    return out


def array(lines, name, values, kind=None):
    if kind is None:
        kind = "u8" if min(values) >= 0 and max(values) < 256 else "i16" if max(values) < 32768 else "u16"
    lines.append(f"public let {name}: [{kind};{len(values)}] = [")
    for i in range(0, len(values), 16):
        lines.append("    " + ", ".join(map(str, values[i:i+16])) + ",")
    lines.append("]")


def generate(source):
    note = ["// Numeric tables from the AV1 Bitstream & Decoding Process Specification v1.0.0 with errata 1.",
            "// Copyright 2018 The Alliance for Open Media. Generated by scripts/generate_av1_tables.py."]
    cdfs = note + ["// Each distribution holds 32768 minus the cumulative probability, padded to 2, 4, 8 or 16",
                   "// entries. The entry of the last symbol is always zero, so it stores the adaptation count."]
    values, layout = [], []
    for name, symbols, copies in CDFS:
        table = source.values(f"Default_{name}_Cdf", None)
        if table is None:
            raise ValueError(f"missing CDF {name}")
        cdfs.append(f"public const {name.lower()} = {len(values)}")
        layout += [len(values), stride(symbols), symbols]
        values += invert(name, table, symbols)*copies
    cdfs.append(f"public const mode_count = {len(values)}")
    groups = [[] for _ in range(4)]
    for name, symbols in COEFFICIENTS:
        table = invert(name, source.values(f"Default_{name}_Cdf", None), symbols)
        cdfs.append(f"public const {name.lower()} = {len(values)+len(groups[0])}")
        layout += [len(values)+len(groups[0]), stride(symbols), symbols]
        size = len(table)//4
        for i in range(4):
            groups[i] += table[size*i:size*(i+1)]
    cdfs.append(f"public const count = {len(values)+len(groups[0])}")
    cdfs.append("// First entry, spacing and symbol count of each group of distributions.")
    array(cdfs, "layout", layout, "u16")
    array(cdfs, "mode_defaults", values, "u16")
    array(cdfs, "coefficient_defaults", sum(groups, []), "u16")
    tables = list(note)
    for name, size in TABLES.items():
        found = source.values(name, size)
        if found is not None:
            if name == "Intra_Filter_Taps":
                found = [found[56*mode+7*k+i] for mode in range(5) for i in range(7) for k in range(8)]
            array(tables, name.lower(), found)
    scans, offsets = [], []
    for kind in ("Default", "Mrow", "Mcol"):
        for size in TRANSFORMS:
            table = source.values(f"{kind}_Scan_{size.lower()}", None)
            offsets.append(len(scans) if table else 0)
            scans += table or []
    array(tables, "scan_offset", offsets, "u16")
    array(tables, "scans", scans, "u16")
    matrices = list(note)
    array(matrices, "offset", source.values("Qm_Offset", 19), "u16")
    array(matrices, "levels", source.values("Quantizer_Matrix", 15*2*3344), "u8")
    return {"av1_cdfs": cdfs, "av1_tables": tables, "av1_matrices": matrices}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = ""
    with tarfile.open(args.archive) as archive:
        members = {Path(m.name).name: m for m in archive.getmembers() if m.isfile()}
        for name, digest in CHAPTERS.items():
            data = archive.extractfile(members[name]).read()
            if hashlib.sha256(data).hexdigest() != digest:
                parser.error(f"{name} differs from the v1.0.0-errata1 specification")
            text += data.decode().replace("\\", "") + "\n"
    failed = False
    for name, lines in generate(Source(text)).items():
        path = ROOT/f"src/codecs/av1/{name}.yugo"
        output = "\n".join(lines) + "\n"
        if args.check:
            failed |= not path.exists() or path.read_text() != output
        else:
            path.write_text(output)
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
