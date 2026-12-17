# Sixteen moving states and four live cells

Four cells on one row encode every possible four-bit word. A common western control advances the register forever. Alternatively, a finite control advances it a chosen number of times and fires a common launcher. The ending pulse still carries all four bits, even when the cells further east are arbitrary.

The register moves **seven sites west every 16 ticks**. Its operation is a fixed cycle. The [nine-state return](../holly_nine_return/README.md) still has the stronger property of coming back to fixed sites and supporting programmable updates. [Thirteen distinguishable arrivals](../holly_sixteen_pass/README.md) have been verified, and [ten states return to fixed sites](../holly_sixteen_ten/README.md). The full sixteen-state stationary return remains open here.

## Reading the data

Use site 0 for the initial left edge of the register. At step `k`, tick `16k+10`, sample sites `−7k + (15, 19, 23, 24)` in increasing order. The first site is the least significant bit. Starting from phase 0 the readings in hexadecimal are

```
2 4 1 8 0 5 b 9 f e c d 6 3 7 a
```

Each of the sixteen entries occurs exactly once. Phase `i` starts at entry `i` and advances one position per step. A complete lap takes 256 ticks and displaces the packet 112 sites west. The control supply is identical for every initial phase. In particular the four observed bits can each vary independently across the sixteen choices. This result does not permit four independent write operations.

If the supply instead ends in a launch after `k` spins, read tick `16k+653`. The pulse starts at `p = −7k−646`. Its 400 known sites include another four simultaneous taps at `p + (262, 268, 278, 293)`. Their hexadecimal values by phase at launch are

```
1 7 a 0 2 d e 9 8 f 6 b 5 3 c 4
```

All sites west of the pulse then agree with a freely chosen continuation in the pulse frame. The launch preserves four bits of information in a new encoding. This step still needs a way to convert all sixteen cases into usable arrivals.

## Construction and checks

* [Tack](../../../Rule30/HiddenTileHollySixteenTack.lean) lists the 16 codewords of lengths 27 through 38 and a shared 19-site launch command, 210616.
* [Climb](../../../Rule30/HiddenTileHollySixteenClimb.lean) uses a 1,280-site blank spacer to expose 400 known sites. Its proof assumes no eastern padding.
* [Spin](../../../Rule30/HiddenTileHollySixteenSpin.lean) appends a 23-site command, 612993, on the west. It tracks sets of possible four-bit endings during all 16 ticks. The western boundary pairs agree across all cases. This allows a common inverse construction of the supply.
* [Read](../../../Rule30/HiddenTileHollySixteenRead.lean) verifies each physical tap and the two inverse tables.
* [Run](../../../Rule30/HiddenTileHollySixteenRun.lean) proves arbitrary finite spin counts followed by a launch. It also constructs a single infinite initial supply, with any given western cell determined by finitely many steps. [An explicit western period of 59,859 sites](../holly_sixteen_west/README.md) now realizes the infinite spin with a 734-cell input patch.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen --steps 17
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen.py
```

The replay builds the initial row before running Rule 30. It checks every intermediate codeword, each set of live taps, the full 400-site pulse and the requested western continuation on the same orbit. There are no mid-run edits.
