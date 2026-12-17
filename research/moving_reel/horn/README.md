# A fixed receiver for the third Track stream

The [Sieve](../sieve/README.md) computation can now start in an
undisturbed receiver. Its first high sets a physical marker, even after
arbitrarily many low inputs. A fixed test then checks the marker. The
same Rule 30 orbit produces the generated register, two stages of
selection, the marker and the test result.

## Timing and meaning

Start an eight-phase Track machine in the false half with a nonempty
register `u`. The [input](../../../Rule30/MovingReelHornDeck.lean) installs a
bank for every one in the binary length of `u`. Bit `i` enables the
bank for every `2^(i+1)`-th input bit starting at index zero. Each zero
in the binary length installs an eleven-tick gap. For even input lengths,
one gap takes the entire initial row to the exact encoding of the
halved register. The encoder does not select the winning bank.

Let `h` be the index of the lowest set length bit and `v` the first
true-half register. Its [bank](../../../Rule30/MovingReelHornBank.lean) begins
at tick `11h`. The following times are relative to that tick. The
program is `111110000`. The odd-indexed bits of `v` emit a single zero
or the nine-bit program to form `y`. Write `T = 11 len(y)`.

| Site | Tick | Observable |
|---|---|---|
| −17 | 5 + 11i | `y[i]` |
| −15 | 7 + 11i | `y[i]` at even indices, zero elsewhere |
| −13 | 9 + 11i | `y[i]` at indices 2 modulo 4, zero elsewhere |
| 9 | T | One iff the third stream had any high |
| −2 through 1 | T + 163 | First `0011` if the third stream had no high |

When the third stream has a high, the four-cell window stays quiet
forever. Monitoring starts at tick zero, including the initial gaps.
The [receiver](../../../Rule30/MovingReelHornReceiver.lean) tests an OR. Every
run of five consecutive ones includes a selected index, so the OR of
the third stream also agrees with the OR of the raw odd lane.

For `len(v)` equal to 3 modulo 4, the third stream supplies all bits
selecting the next substitution, with zeros between slots. The
[Track proof](../../../Rule30/MovingReelHornTrack.lean) establishes the true,
false, true phases and connects the exact first report to this empty
selection. On a live return the archived even bits drive their own
three streams starting at `T + 253`.

## Edits and ordinary dynamics

A [packed eastern cone](../../../Rule30/MovingReelHorn.lean) establishes the
first marker write directly from the periodic medium. [Synchronization](../../../Rule30/MovingReelHornSync.lean)
shows that the marked and dormant receiver states have the same three
output streams. The [clearance proof](../../../Rule30/MovingReelHornDock.lean)
covers the next bank. Outside `[−40−4576(n+12(floor(log₂ n)+1)), −17]`
the input agrees with a fixed period-143 background, where `n = len(u)`.

For a separate diagnostic, let `r` count leading low bits in the
odd lane before its first high. Flip just the first selected high
at site −13. The [edit calculation](../../../Rule30/MovingReelHornEdit.lean)
and [arbitrary suffix theorem](../../../Rule30/MovingReelHornCausal.lean)
give the following delays to the first physical report.

| r modulo 4 | Ticks after edit |
|---|---|
| 0 | 15 |
| 1 | 80 |
| 2 | 13 |
| 3 | 30 |

The edit demonstrates sensitivity of the receiver. It can disrupt
other cells. It is absent from the ordinary computation.

## Scope and replay

For a [compiled controller](../../../Rule30/MovingReelHornCompiler.lean) the
contact is equivalent to a live activation. The literal expansion shown
here covers one program. The general compiler result concerns the
zero test. The fixed-payload halting equivalence quantifies over
supplied false-half registers along a source run. Feeding successive
activations from the same orbit remains open.

```sh
lake build Rule30.MovingReelHornCompiler
python3 -m research moving_reel_horn 0000000000100 --full
python3 -m unittest discover -s tests -p test_moving_reel_horn.py
```

The example starts the true half at `0000010`, generates
`00111110000`, and selects `110`. It stays quiet. The separate edit
at tick 31 gives a first report at tick 44. The replay uses bounded
light cones by default and the complete input bound with `--full`.
