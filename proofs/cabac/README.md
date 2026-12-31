# Proof that the CABAC reader decodes correctly

`python3 check.py` proves with HOL4 that three ARM64 kernels decode as H.264 says. `codec_kernels.decode_bin` performs
DecodeDecision (9.3.3.2.1). `codec_kernels.reserve_bits` reads more of the input without changing what is decoded.
`avc_kernels.scan_positions` reads the significance flags of a whole block (7.3.5.3.3). It needs a Yugo checkout, 5eade1b or later, with its
proof backends (`--yugo DIR`, default `~/yugolang`), which it does not change. `--fresh` proves everything
again, which takes several minutes and up to 1.8 GB for each of `--jobs` processes.

The proving can run on another computer, which then needs only Python and HOL4, prepared as Yugo's
`docs/handwritten-proofs.md` says. Run `python3 check.py --export-only` here, which takes seconds. Copy this folder
with `build/proof`, and run `python3 check.py --prove-only --hol DIR` there.

The main theorem for `decode_bin` is `decode_bin_decodes` in `proofs/hol4/CabacCorrectScript.sml`. For every bitstream, decoder
state and context, running the machine code returns, and then:

- the bin, the range, the offset, the position in the stream and the context are those of the standard
- at most 7 bits were used, and `used` grew by that number
- only `range`, `gap`, `used` and the byte of the context changed, and the registers a caller relies on are kept

`decode_bin_equiv` is the contract that `yugoc proof export` generates for `src/step/step.yugo`.

For `reserve_bits` it is `reserve_27_decodes`, `reserve_41_decodes` and `reserve_48_decodes` in
`CabacReserveScript.sml`, one for each limit that the player uses. For every input and decoder state, running the
machine code returns, and then:

- the reader stands for the same decoder: the same range, offset and position in the stream
- at most `limit` read-ahead bits are used, so with any of these limits `decode_bin` has the 7 bits it needs
- only `gap`, `used` and `cursor` changed, and the registers a caller relies on are kept

`reserve_27_equiv`, `reserve_41_equiv` and `reserve_48_equiv` are the exported contracts with one more assumption,
that unaligned loads are allowed (BW-YUGO-056).

For the scan loop, `avc_kernels.scan_positions`, it is `scan_decodes` in `CabacScanCorrectScript.sml`. For every
bitstream, decoder state, number of positions and valid contexts, running the machine code returns, and then
(the contexts of the significant flags and those of the last flags may lie anywhere, as long as they do not overlap):

- the mask holds the flags that the syntax of 7.3.5.3.3 gives, from bit 63 down, with the implicit last one
- the contexts, the range, the offset and the position in the stream are those of the standard after the last flag
- at most 55 read-ahead bits are used, and all the read-ahead bits lie in the input
- outside the five words of state, the contexts and 48 bytes of stack, memory is unchanged, and the registers a
  caller relies on are kept

It is about `scan` in `src/scan/scan.yugo`, a function around the loop from the player's source. The contract that
`yugoc proof export` generates for `scan`, that it equals `scan_ref`, is not proved.

## The engine in plain Yugo

These are plain Yugo functions, not assembly, so the proofs are about the source, in the meaning that Yugo's exporter
gives it. They do not cover the machine code that the compiler makes from it.

| Theorem | Function in the player | Clause |
| --- | --- | --- |
| `read_runs` | `codec_bits.read`, up to 32 bits | 7.2, read_bits |
| `start_decodes` | `cabac.Engine.start` | 9.3.1.2, initialization |
| `decision_decodes` | `cabac.Engine.decision` | 9.3.3.2.1, DecodeDecision |
| `bypass_decodes` | `cabac.Engine.bypass` | 9.3.3.2.3, DecodeBypass |
| `terminate_decodes` | `cabac.Engine.terminate` | 9.3.3.2.4, DecodeTerminate |
| `three_flags_decode` | `cabac.Engine.three_flags` | DecodeDecision, three times |
| `flag_pair_decodes` | `cabac.Engine.flag_pair` | DecodeDecision, and again after a one |
| `signed_unit_decodes` | `cabac.Engine.signed_unit` | DecodeDecision, and DecodeBypass after a zero |
| `bypass_bits_decode` | `cabac.Engine.bypass_bits`, up to 63 bins | DecodeBypass, n times |
| `window_bypass_decodes` | `avc_cabac_scan.ResidualWindow.bypass_bit` | 9.3.3.2.3, DecodeBypass |
| `open_window_decodes`, `level_window_decodes` | `avc_cabac_scan.open_window` and `level_window` | none: the decoder stays the same |
| `finish_decodes`, `finish_idle` | `avc_cabac_scan.ResidualWindow.finish` | none: the decoder stays the same |

For every input and valid decoder state, `decision`, `bypass` and `terminate` return without a trap, and then:

- when the input has the bits that the standard reads, the bin, the range, the offset, the position in the stream and,
  for `decision`, the context are those of the standard
- when the input is over, the result is the error `invalid_input` and the position is unchanged

`start` takes any engine. It gives the decoder of 9.3.1.2, or `invalid_input` when the input is too short or codIOffset
is 510 or 511, which the standard forbids. That decoder is valid. `decision` leaves a valid decoder and a valid
context, and `bypass` (`bypass_valid`) and `terminate` after a zero (`terminate_valid`) leave a valid decoder. So the
theorems apply to every bin of a sequence of these calls that begins with `start`.

The four functions for several bins take a shortcut: they check the input once, shift once for a decision and its sign,
or divide to get all bypass bins together. They give the same bins, decoder and contexts as the steps of the standard
one after the other, and they leave a valid decoder (`bypasses_valid` for `bypass_bits`). When the input ends before the
last bin, the result is `invalid_input`. The theorems do not say what the engine, the contexts of the flags and the
position are then, except that `bypass_bits` stops at the end of the input. The contexts of `three_flags` and
`flag_pair` are an array, and the indices may be equal.

`terminate` does not renormalize after a one, as the standard says. `bypass_bit` does not read the input. It is
proved for a reader with an unused read-ahead bit, which its callers arrange with `reserve`.

## Between the engine and the residual reader

The engine keeps the offset with up to 32 bits of the input below it. The H.264 residual reader keeps the distance from
the top of the range, with 55 bits below it. The player changes from one to the other around each block:

- `open_window` starts a reader that stands for the same decoder as the engine, at the same position. It needs 8 bytes
  of input from the next unread bit on.
- `level_window` does the same when the input is long enough for the number of levels. Otherwise the reader is not
  active, and the player goes on with the engine.
- `finish` gives the decoder back to the engine and moves the position past the bits that were used. The engine keeps up
  to 32 unread bits. If the reader is not active, nothing changes (`finish_idle`).

`significance_decodes` in `CabacScanHandoverScript.sml` joins these with the machine code of the scan loop. If the
engine stands for a decoder, and the loop gets the state of `open_window` and the input from the current byte on, then
the mask and the contexts are those of 7.3.5.3.3, and the engine that `resume_residual_window` makes from the loop's
result stands for the standard's decoder after the last flag. The input must have the length that `linear_significance`
checks. So `decision`, `bypass` and the others can follow, and their theorems apply.

`check.py` copies `cabac.yugo`, `codec_bits.yugo`, `cabac_tables.yugo` and `avc_cabac_scan.yugo` in a form that the
exporter accepts. Loads become `core.load_be`, which checks the same bounds and reads the same bytes as
`raw.read_value` (BW-YUGO-060). The two global tables become constants with the same values (BW-YUGO-061).

| File in `proofs/hol4` | Content |
| --- | --- |
| `CabacSpecScript.sml` | the standard: Tables 9-44 and 9-45, renormalization, DecodeDecision |
| `CabacAlgScript.sml` | the reader's inverted offset with read-ahead bits means the same as the standard's offset |
| `CabacStepScript.sml` | one step on 64-bit words decodes as the standard |
| `CabacTableScript.sml` | all 128 rows of `cabac_models.rows` hold the values of the standard's tables |
| `CabacReferenceScript.sml` | the portable Yugo version computes that step |
| `CabacKernelScript.sml` | the 27 instructions compute that step |
| `CabacStreamScript.sml`, `CabacWindowScript.sml` | the bytes of the input as the standard's bits, and what a refill reads |
| `CabacRefillReferenceScript.sml` | the portable Yugo version computes that refill |
| `CabacRefillLib.sml`, `CabacRefill27Script.sml`, `41`, `48` | the 22 instructions compute that refill, for each limit |
| `CabacScanSpecScript.sml` | the standard: which positions of a block have a coefficient (7.3.5.3.3) |
| `CabacScanLoopScript.sml` | how each outcome moves through that syntax, and the bits of the mask |
| `CabacScanDecodeScript.sml`, `CabacScanRefillScript.sml`, `CabacScanLoadScript.sml`, `CabacScanGlueScript.sml` | the pieces of the loop's machine code |
| `CabacScanFrameScript.sml` | what the pieces need and what they leave alone |
| `CabacScanInvariantScript.sml`, `CabacScanMeaningScript.sml` | what holds each time around the loop, and what one decoded flag does to it |
| `CabacScanJoinScript.sml`, `CabacScanWholeScript.sml` | whole positions, then the loop for any number of positions |
| `CabacScanEdgeScript.sml`, `CabacScanMemoryScript.sml` | the code before and after the loop, and its memory |
| `CabacScanCorrectScript.sml` | the theorem for the scan loop |
| `CabacBypassSpecScript.sml` | the standard: DecodeBypass and DecodeTerminate |
| `CabacCacheScript.sml` | the engine's offset with the next bits of the input below it |
| `CabacEngineRefillScript.sml` | what `Engine.refill` reads, also at the end of the input |
| `CabacBypassScript.sml` | the theorems for `bypass` and `terminate` |
| `CabacWindowBypassScript.sml` | the theorem for `bypass_bit` |
| `CabacInitSpecScript.sml` | the standard: initialization of the decoding engine |
| `CabacReadScript.sml` | the theorem for `codec_bits.read` |
| `CabacStartScript.sml` | the theorem for `start`, and what a valid decoder is |
| `CabacIntervalScript.sml` | the engine's two tables hold Tables 9-44 and 9-45, and DecodeDecision with one shift |
| `CabacShiftScript.sml`, `CabacChooseScript.sml` | what `Engine.shift` and `Engine.interval` do |
| `CabacDecisionScript.sml` | the theorem for `decision`, and that valid decoders stay valid |
| `CabacBinsSpecScript.sml` | the standard's steps for several bins in a row |
| `CabacCachedScript.sml` | a decision that needs no check of the input, and contexts in an array |
| `CabacFlagsScript.sml` | the theorems for `three_flags` and `flag_pair` |
| `CabacUnitScript.sml` | the theorem for `signed_unit` |
| `CabacQuotientScript.sml`, `CabacBypassesScript.sml` | bypass bins as a quotient, and the theorem for `bypass_bits` |
| `CabacSwitchScript.sml` | the offset and the distance from the top of the range hold the same decoder |
| `CabacHandoverScript.sml` | the theorems for `open_window`, `level_window` and `finish` |
| `CabacRestScript.sml` | decoding is the same when the input starts at a later byte |
| `CabacScanHandoverScript.sml` | the scan loop between two states of the engine |
| `CabacRunLib.sml` | runs the exported rule of a long function in program order |
| `UnalignedScript.sml` | the unaligned loads of the kernels |
| `MachineRunLib.sml` | runs exported machine code one instruction at a time |
| `CabacMemoryScript.sml`, `MachineScript.sml`, `CabacValuesScript.sml` | supporting lemmas |

## What the proof rests on

- `CabacSpecScript.sml`, `CabacBypassSpecScript.sml`, `CabacInitSpecScript.sml` and `CabacBinsSpecScript.sml` say what
  the standard says. Read them beside the document. The LPS range table in the first was copied from
  `cabac_tables.yugo`, which a script generates from the ITU document.
- HOL4's model of ARMv8, with CLZ and CLS corrected by Yugo (BW-YUGO-054).
- The instructions are those of the kernels' source inside the small functions in `step.yugo` and `scan.yugo`. The
  player inlines the same source with other registers.
- The Yugo code of `linear_significance` and `linear_scan` around the loop (`significance_decodes` states what they pass
  on, but is not about their code), and the other scan loops (8x8 blocks in H.264, and HEVC), are not
  proved.
- Outside the scan loop, at least 7 of the 55 read-ahead bits must be unused before `decode_bin`. The scan loop is
  proved to arrange that.
- `scan` starts with no read-ahead bits used, with contexts below 128, and with 8 bytes of input after the last bit
  that a refill can start from. `linear_significance` refills first and checks the input before it calls.
- The system allows unaligned loads (`SCTLR_EL1.A` is clear), as macOS does.
- When `reserve_bits` reads, 8 bytes of input remain from the next unread bit on. The callers check that.
- The input state is valid: range from 256 to 511, and a context below 128.
- For the engine in plain Yugo, the input is shorter than 2^60 bytes, and the caller sets each context to a byte below
  128 (9.3.1.1).

`Engine.suffix`, the decisions of the residual reader for coefficient levels, the initial contexts, the HEVC reader and
the x86-64 kernel are not covered.
