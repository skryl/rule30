# An unmarked command generates the first marked symbol

A two-command cyclic tag program and one stationary receiver work on
**all seven binary tapes of length at most two**, including the empty tape.
The first command is unmarked. It appends 1 when it consumes a one.
The second command is marked. It appends 0 when it consumes a one.
Neither command appends anything on zero. A mark means that the second
command is about to consume a one. Running out of tape is silent.

The alarm is **01 at sites 0 and 1**, starting at tick zero and tested
on every tick. It needs no counter, selected launch, moving probe or
intervention. The [calibrated reader](../../compass_queue/fast/README.md) separately
identifies the command history. The detector has no access to it.

| Tape | First marked launch | First 0110 at 25–28 | First 01 at 0–1 | Permanent silence certified |
|---|---:|---:|---:|---:|
| Empty | Never | 2,379 | Never | 6,060 |
| 0 | Never | 219 | Never | 3,980 |
| 1 | 196 | 319 | 15,390 | — |
| 00 | Never | 119 | Never | 1,120 |
| 01 | 12 | 1,379 | 1,630 | — |
| 10 | 14,180 | 14,539 | 18,260 | — |
| 11 | 1,540 | 2,399 | 4,370 | — |

The short pulse 0110 appears even on every negative input. The
[closed set of prefixes](../../../Rule30/WatchRanks.lean) proves silence on all
remaining ticks after each negative certificate. The replay horizon
limits only the independent numerical check.

## A common installation

The [Sentry](../sentry/README.md) core at sites 1–28 is 0xABF1DE4.
The 17-bit spacer at 29–45 is 0x1AA82. Numbers have their low bit at
the smaller site. The left background has period 155 and the right
background is blank.

Put the six-bit header 55 at the top of a 23-bit register with 17
zeros below it. In coordinates moving right one site per tick the
update is `x XOR ((x >> 1) OR (x >> 2))`. Apply that update to this
register for `1 + 4 × (B(w) + 1)` ticks, where B is the ordinary
[Queue packing](../../compass_queue/overview/README.md) of the input w. Install the 23 bits
at sites 46–68. This recipe produces seven different rows. The only
input-dependent operation is the standard encoding of the initial age.
The finite search chose one spacer for the entire family.

The moving header repeats after four ticks. It stores both table
entries and is unchanged by the receiver. The reader calibrates its
taps using the initial row. At each command it recovers the current
tape from the actual moving band and finds the next launch. The
intervals in this interpretation can be arbitrarily large on general
Queue inputs. No such schedule appears in the receiver.

## Which writes actually matter?

**Tape 1.** At tick 196 the first command has just made a one.
Changing only site 249 at that tick suppresses the eventual alarm.
The early 0110 still appears at 319 in the replay. The first
generated marked symbol can therefore affect what the stationary
detector reports. With tape 01, changing the corresponding site 65
at tick 12 also suppresses the report.

**Tape 10.** The successive tapes are 10, 01, 1, 1. At the second
launch the marked instruction sees a zero, so the computation goes
on. The first genuine mark occurs on the fourth launch.

| Tick | Phase | Tape | Event |
|---:|---:|---|---|
| 0 | 0 | 10 | Start an unmarked append |
| 1,540 | 1 | 01 | The survivor at site 1,586 matters |
| 1,636 | 0 | 1 | Start the next append |
| 14,180 | 1 | 1 | The new mark is at site 14,217 |
| 18,260 | | | The detector first reports |

A diagnostic changing only site 1,586 at tick 1,540 makes the alarm
permanently silent. Changing site 14,217 at tick 14,180 to **either**
value leaves the report time unchanged. Only 4,080 ticks remain. No
Rule 30 signal can travel that far in the time available. The Lean
proof checks this light-cone exclusion explicitly.

This distinction limits the claim. On the stated family the detector
recognizes eventual marking exactly and reports after the first mark.
It can depend on an earlier write that predicts a later mark. We
still need a receiver that works after arbitrarily many commands and
rejects every false contact on infinite unmarked runs. This is a
finite input result. Universality remains open.

## Verification

All proofs are under `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark`.

| Module | What it checks |
|---|---|
| [FirstMark](../../../Rule30/WatchHeadFirstMark.lean) | Program, coverage and source classification |
| [FirstRow](../../../Rule30/WatchHeadFirstRow.lean) | Common encoding, header, taps and independent moving reader |
| [FirstPulse](../../../Rule30/WatchHeadFirstPulse.lean) | Exact first reports and infinite silence |
| [FirstEdit](../../../Rule30/WatchHeadFirstEdit.lean) | Three individual diagnostic changes |
| [FirstReach](../../../Rule30/WatchHeadFirstReach.lean) | Launch times, marker positions and causal limit |

```sh
lake build Rule30.WatchHeadFirstReach
make orbit_fast
python3 -m research watch_head_first --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_first.py
```

To repeat the optional spacer search, use the following commands.
The native build uses AVX-512 when available and otherwise a scalar loop.

```sh
g++ -O3 -march=native -std=c++17 native/watch_head_first_search.cpp -o /tmp/first-search
/tmp/first-search 17
```

The search can discard a working seed if its certificate falls outside
the search horizon or its first contact is too early for the search
filter. It makes no claim of minimality. The Lean proofs do not trust
the search output.
