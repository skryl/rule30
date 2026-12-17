# Two externally clocked counters in one Rule 30 row

One moving readout supports an arbitrary `Rule30.Two` program,
including loops with no advance limit on either counter. Both
zero branches consult the current row. The program label, timing,
readout and field widths are **external**. There is no proof of a
physical program counter or stationary detector here.

Two protocols share the encoding. The signed one uses a single
site change when direction reverses. The positive one needs no
interventions at all. In that version even different programs
observe the same fixed Rule 30 orbit at different dates. The
choice of observation times does meaningful computation, so this
does not establish autonomous universality.

## A pair of registers

Use the [moving register](../probe_mirror/README.md) with
256 ticks per visit. Reserve k extra bits for X and l for Y.
The capacities are R = 8·2^k and S = 2^l. On a circle of size
C = R·S the register holds X + R·Y. Initial widths are the bit
lengths of floor(X/8) and Y, counting zero as length zero.
Start the positive seed on blank tails and let it evolve for
X + R·Y visits. No future instruction count or branch itinerary
enters this initialization.

Allow two full periods at the beginning of an instruction. The
first calibrates the physical tap positions. The next gives the
wait d to the first full zero, with d = 0 for an immediate zero.
An all-low event on just the first field tests X = 0. In the
negative direction Y = 0 exactly when d < R. In the positive
direction the criterion is d = 0 or C < d + R. Both decisions
use physical events. A binary reading is checked separately.

* Increment X by advancing one positive visit. Increment Y by
  advancing R positive visits. A second zero test on the changed
  field decides whether to expand it.
* Debit a nonzero field by one negative visit for X or R negative
  visits for Y. Alternatively stay positive and advance C−1 or
  C−R visits. Neither debit changes the other field.
* A zero debit takes its zero exit after the initial two periods.
  A halted program holds the same logical state on repeated reads.

On a direction change the signed protocol uses the measured-zero
reflection from the moving register. It edits exactly site t−1 at
tick t. The positive protocol never edits a cell.

## Expanding only when needed

After a Y rollover the ordinary phase is X alone. Clear the extra
bit at doubled precision using the moving register's widening
operation. Advance C more visits to obtain C + X, and double S.

After an X rollover the ordinary phase is R·(Y+1) modulo C.
Let p = C−d for the post-write measurement, taking p = C at an
immediate zero. Then p = R·(Y+1) even if the whole register just
wrapped. Reach a measured zero at doubled precision. Advance
another 2p−R positive visits to get R + 2R·Y.
Now double R. This physically shifts the upper field while
preserving Y. No software reloading of the old counter pair occurs.

Each signed operation costs at least 2C and fewer than 14C visits.
The unedited cost lies between 2C and 9C. For B = X₀ + Y₀ + n
after n instructions, C ≤ (2B+8)(2B+1). The unedited date including
loading is at most (9n+1)(2B+8)(2B+1) visits.

## Replay

The demo starts from (7,1) and forces both kinds of expansion.
Each column records a date in visits, before the instruction.

| Instruction | Live pair | Signed | Unedited |
| --- | --- | ---: | ---: |
| incX | (7,1) | 15 | 15 |
| incY | (8,1) | 120 | 120 |
| decX | (8,2) | 296 | 296 |
| decY | (7,2) | 729 | 487 |
| incX | (7,1) | 1001 | 663 |
| halt | (8,1) | 1432 | 920 |

The signed replay changes site 131071 at tick 131072 and site
311295 at tick 311296. Both replays check the observed windows
against a single full Rule 30 cone. A separate loop test transfers
X to Y, drains Y and takes both zero exits.

```sh
lake build Rule30.DoubleTapeProbeDuoPassRun
make orbit_fast
python3 -B -m research double_tape_probe_duo --confirm
python3 -B -m research double_tape_probe_duo --unedited --confirm
python3 -B -m unittest discover -s tests -p test_double_tape_probe_duo.py
```

The Lean namespace ends in `Counter.Drive.Octet.Mirror.Duo`.
`simulate` and `physical` cover the signed controller, including
the one-site bound. `Pass.simulate`, `Pass.rate` and `Pass.extent`
cover the unedited orbit and clock. The fast observer retains a
finite calibration strip, tap locations, field widths and timing
information. The strip and timers can grow with the computation.
