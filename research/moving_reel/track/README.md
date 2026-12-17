# A generated signal selects recurring Track operations

Two autonomous Rule 30 orbits execute [Track](../../double_relay_bobbin_track/overview/README.md)
with the same short substitution word `P = 01101`. On the same input
tape, a physical phase bit selects either halving or substitution. Both
orbits keep using their results forever. Their tapes have at most six
bits, and both runs are periodic at the reader. **This is a bounded
example.** The program and tapes needed for the general counter
compiler remain outside this construction.

## Operations and local readout

* Phase 0 keeps positions 0, 2, 4, … of the old tape.
* Phase 1 keeps positions 1, 3, 5, … and replaces each retained 1 by
  `01101` and each retained 0 by `0`.
* An odd old length toggles the phase. An even length preserves it.

[The readout](../../../Rule30/MovingReelTrack.lean) looks only at sites −12
through 10 of one row. It uses the same sites in every case.

| Value | Physical sites |
| --- | --- |
| Strobe | Site 6 high, sites 8 and −12 low |
| Phase | 9 |
| Length | For sites (−10, 7), `00` gives 5, `01` gives 6, `10` gives 3, `11` gives 2 |
| Tape | Take that many bits in order from −5, −11, 5, 10, 0, 4 |

All twelve sites are distinct. A strobe always leads to the next
Track state at the very next strobe, one to seven ticks later. The
reader never changes any cells. The output phase is the input phase
for the next turn.

## One optional pulse

Start with the [Spark](../spark/README.md) encoder on `n` zeros
followed by one phase bit. For every `n`, the only possible changes
to the common 143-periodic background are in a finite patch west of
the reader. A 1 launches a pulse. A 0 leaves the background intact.
At tick `470 + 143n`, both tapes read `01101` and the phase at site 9
equals the input bit. This date is the end of initialization. From
then on the strobe alone selects the following rows every eleven ticks.

| Relative tick | Without pulse | With pulse |
| --- | --- | --- |
| 0 | 0, 01101 | 1, 01101 |
| 2 | | 0, 011010 |
| 5 | | 0, 011 |
| 7 | 1, 011 | |
| 10 | | 1, 01 |
| 11 | 0, 01101 | 1, 01101 |

[The projection proof](../../../Rule30/MovingReelTrackProjection.lean) uses an
invariant for eleven adjacent sites and the periodic region to their
west. It does not require the full row to repeat.
[The execution proof](../../../Rule30/MovingReelTrackRun.lean) establishes the
exact turn rule, silence between successive strobes and progress
through every turn. `Executes.cyclic` relates each seen state to
ordinary cyclic tag commands in the corresponding eight-rule table.

## One initial cell

A second pair starts on tape `011` at tick zero. The rows agree
everywhere except site 9. With that site high, the first turn
produces `0, 01101` after four ticks. With it low, the first turn
produces `1, 01` after three ticks and the next produces `1, 01101`
at tick four. These runs continue around the two respective cycles
forever. [The initial transient](../../../Rule30/MovingReelTrackSwitch.lean)
and [all subsequent turns](../../../Rule30/MovingReelTrackReturn.lean) use
the same strobe, with no waiting period.

There are two further diagnostic experiments. In the dormant orbit,
changing only site 9 at any occurrence of the three-bit tape switches
all subsequent operations to the four-turn cycle. On the five-bit tape
the same intervention redirects [the next two turns](../../../Rule30/MovingReelTrackCausal.lean).
Only the three-bit intervention has the indefinite guarantee. These
edits test causal sensitivity separately from the autonomous runs.

`Executes.live` proves that neither compiled cyclic tag execution
halts. A general Rule 30 implementation would still need arbitrary
tapes, the larger program words and an exact empty-tape signal.

## Replay

```sh
python3 -m research moving_reel_track 1 --delay 3 --ticks 11000
python3 -m research moving_reel_track 0 --pin --ticks 11000
python3 -m unittest discover -s tests -p test_moving_reel_track.py
lake build Rule30.MovingReelTrackCausal
```

The replay samples every tick in the requested interval, checking each
strobe against a separate implementation of the Track turn. The Lean
proofs cover unbounded execution time.
