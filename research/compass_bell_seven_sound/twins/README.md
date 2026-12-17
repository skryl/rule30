# Twins compares digits until a tag queue really empties

A fixed twelve-phase program operates on two unary counts m and n.
Its actual empty-tape halting condition is **m ≠ n**. The
[Pilot](../pilot/README.md) installation misses a
high at site 0 precisely on these inputs. If m = n, site 0 keeps
the same 13-tick rhythm forever. Both decisions remain nonregular
even on inputs guaranteed to compare any chosen number of matching
low digits first.

The installer chooses a generation budget from input length. It then
computes the number of commands and strobe age at that boundary by
composing folds over the input. Only this one inspection is prepared.
Neither a digit comparison nor an empty-tape test enters the installer.
The local observer compares one cell with itself thirteen ticks earlier
on every tick.

## How a wrong digit shuts down the source

Start in phase 0 with `U^m D U^n E`, where U, D and E are respectively
`100000`, `001000` and `000010`. Only a one appends. The appendants
are as follows.

| Phase | Appendant |
| --- | --- |
| 2, 8 | D |
| 4 | One zero bit |
| 6 | U |
| 10 | E |
| All other phases | Empty |

As in [Digits](../../compass_bell/digits/README.md), each U consumes half a
cycle, so only every second U makes a copy. D always makes a copy.
If the counts have the same parity, E copies itself and the next
generation starts in phase 0 with both counts halved, rounding down.
Once the counts are both zero, DE continues to regenerate by two
fresh appends per pass.

If the parities differ, E writes **one extra zero**. The next
generation begins in phase 6 and ends in an odd phase. That pass
still copies D. But now every one of the resulting nonempty
generation is read in an odd phase. The program writes nothing.
The genuine empty delimiter follows. At a budget of exactly d+2
generations, the receiver breaks precisely when m and n differ
modulo 2^d.

The default layout takes d equal to the binary length of the
number of six-bit units in the initial tape. This handles every
m and n, including zero. A separate calculation of the positive
branch cannot replace the raw moving cell. Lowering the real
delimiter in a diagnostic copy prevents every subsequent loss on
that trajectory. The ordinary orbit requires no such intervention.

## A late mismatch

On counts 20 and 12, the low three pairs match. One more comparison
introduces the extra zero.

| Completed passes | Commands | Phase | Tape length | Nonempty writes during next pass |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 204 | 18 |
| 1 | 204 | 0 | 108 | 10 |
| 2 | 312 | 0 | 60 | 5 |
| 3 | 372 | 0 | 30 | 4 |
| 4 | 402 | 6 | 19 | 3 |
| 5 | 421 | 1 | 18 | 0 |
| 6 | 439 | 7 | 0 | 0 |

With a budget of five passes the prepared observer stays quiet
forever. With six passes it breaks at the actual loss. Larger
budgets give that same initial row. For 20 and 20 there is no
exhaustion or loss at any budget.

[Copies](../../../Rule30/CompassBellApertureSevenSoundPortPilotCopies.lean)
identifies the D writer on the same moving Queue every time a
pass starts in the comparison format. Taking counts 2^h m and
2^h n with m+n positive gives at least h+1 such genuine nonempty
appends before the selected inspection. A lower bound h on the
number of matching passes still lets a common second count
distinguish any two first counts. [Compare](../../../Rule30/CompassBellApertureSevenSoundPortPilotCompare.lean)
uses this to rule out every finite automaton on the source words.

## Scope and replay

The standard bound covers this fixed program on the specified
input family. The initial timing and patch can depend on the
whole input. The result still leaves open a receiver that can
wait for an unrestricted computation without a prepared inspection.
The physical rows are extremely large. The replay compares source
generations and installer ages, then reports conditional loss
sizes for the two possible strobe multipliers. It does not
enumerate the Rule 30 spacetime diagram.

Import `Rule30.CompassBellApertureSevenSoundPortPilotCopies`.
The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins`.
See `test`, `hit`, `miss`, `all`, `decideAll`, `separate`,
`intrinsic`, `actual` and `physical`.

```sh
lake build Rule30.CompassBellApertureSevenSoundPortPilotCopies
python -m research compass_bell_aperture_seven_sound_twins 20 12
python -m research compass_bell_aperture_seven_sound_twins 20 12 --digits 3
python -m research compass_bell_aperture_seven_sound_twins 20 20
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_twins.py
```
