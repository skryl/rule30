# Three ordered candidates followed by arbitrary unmarked data

Use the cyclic tag rules **ε, 10** starting at phase zero. A logical
one at phase zero marks a command. Give the machine the tape

```text
a 0 b 0 c  x₀ 0  x₁ 0  …  xₙ₋₁ 0
```

Every displayed variable is a separate initial cell. The number of
pairs is arbitrary, including zero. The [oscillator](../free/README.md)
at **site 3** repeats `10101111100` from tick zero. Its first departure
completes the five-sample word `11101`. It then fails every test for
eleven-tick periodicity on 45 consecutive samples. The simultaneous
spatial word `11011` at sites 0 through 4 occurs exactly once on
positive inputs and never on negative ones.

| Candidates abc | First mark | Physical cell and value | First accepted sample | First break |
| --- | ---: | --- | ---: | ---: |
| 1xx | 0 | Site 87 high | 220 | 252 |
| 011 | 9 | Site 93 low | 352 | 384 |
| 010 | 9 | Site 93 low | 418 | 450 |
| 001 | 45 | Site 126 high | 781 | 813 |
| 000 | Never | All three miss | Never | Never |

The candidate times and sites are fixed. The first two misses
consume four zeros in total, with the intervening unmarked commands
at ticks 3 and 21. Each of the three possible first marks has a
disjoint range of response times. In particular the response to a
mark at tick 9 can also depend on the next candidate.

## The productive negative branch

On 000 an all-zero suffix empties after exactly the initial tape
length in commands. If **any** pair starts with one, the Queue runs
forever and writes 10 infinitely often. Every such one arrives in
phase one. Its 10 replacement rejoins the same pairing, so every
subsequent phase-zero trial also misses. The proof of `writes`
gives a physically parsed write after any requested tick and
command count. Both commands and time continue unboundedly while
site 3 keeps its original rhythm.

The positive window has only **three original candidates**. In this
layout a generated one cannot mark. The [two-writer example](../binary/README.md)
covers different tapes that can mark on a generated one.

## Placement and the two readers

The west is the usual period-143 field after five cells. With
site 1 as the low bit, the nearby input is

```python
z = 0x1014B19F9B | (a << 33) | (b << 30) | (c << 27)
nearby = 0xCF6A2E21A5A8E | (z << 53)
```

The first five symbols occupy sites 87, 86, 84, 83, 81 in order.
After the blank gap, the pairs begin at site 4096. Put one more
one at site 4096 + 2n to delimit the record, followed by a zero
tail. A change of any variable flips just its one cell. The
encoding uses no stopping test or computed verdict.

Both external moving readers obtain the full initial tape from
those literal cells and the rightmost one. They use the binary
age of the tape as their common calibration. At tick t a moving
coordinate i means physical site i+t. Both readers inspect the
literal appendant 10 in the evolving row.

* The **inner reader** has header 90. Its reference clock uses
  the nearby row with the pairs and delimiter removed. The
  light cone transfers its complete comparison band and header
  to the actual row whenever 91 + 2t < 4096. This covers every
  candidate, including all tape and command comparisons.
* The **outer reader** uses the rightmost one as header on the
  full row. Its clock remains valid through every subsequent
  launch, however many writes occur.

The readers agree on the parsed tape, mark and command duration
through the first mark or the third miss. The stationary site-3
test uses neither reader nor any external timing signal. The
functional simulation also proves that equal orbit rows imply
equal input and elapsed time, despite the variable record length.

## Single-cell tests and a limit

Flip the physical cell in the table at its marked tick. The
original inner calibration then rejects **all** proposed tapes
and command indices on each of the seven positive patterns.

* On 100, 010, 011 and 001 that one intervention restores the
  waiting rhythm and suppresses the report forever. For 011 the
  edit of site 93 at tick 9 differs from an initial change of b.
  The latter produces 001 and a break at tick 813.
* On 101, 110 and 111 the edit at tick zero is a different legal
  input. Its own fresh calibration selects a later candidate.
  The oscillator breaks at tick 813, 450 or 384 respectively.

These tests concern the **inner** moving tap and the stationary
oscillator. No loss of the outer parse is asserted after an edit.

There is a direct locality limit. For 000 any change to the initial
row strictly east of **464**, including an infinite replacement,
preserves the waiting rhythm forever. For all eight patterns,
agreement through **808** suffices to fix the first break or
permanent silence. These are sufficient bounds for these prefixes.
An arbitrary stream beyond the gap cannot supply a later trigger.

## Check

```sh
lake build Rule30.QuickStopShelfRadius
python -m research quick_stop_shelf --edits
python -m research quick_stop_shelf 00000100010 --backend python
python -m unittest discover -s tests -p test_quick_stop_shelf.py
```

The Lean namespace is `Rule30.Quick.Stop.Free.Port.Shelf`.
`QuickStopShelfResult` collects `dual`, `cells`, `commands`,
`firstReport` and `writes`. The simulation gives `single` and
`correct`. The edits use `first_denied`, `second_denied`,
`third_denied`, `takeOver` and `reject`. The final module adds
`payloadChange`, `radii` and `sealed`. Python uses exact finite
cones for the replay. Induction in Lean supplies the infinite
continuations.
