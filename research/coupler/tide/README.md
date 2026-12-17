# A Flare clock waits through arbitrarily many Drain writes

For the [Drain program](../../compass_queue/flare_resend_drain/README.md) `(10, 0)`,
a fixed detector at **site 2** reports exactly when the tape eventually
empties on the following infinite family. The two runs have a common
western half-line through arbitrarily many real writes. Its bits cannot
already guarantee silence. At the chosen launch one further cell suffices
to guarantee silence against **every** eastern continuation.

Two layouts give this property. One takes the last generated zero at the
head. The other takes the actual empty-state tap. Both use a single
[scheduled Flare opening](../../compass_queue/flare_dispatch/README.md). The size
parameter still determines the candidate time in advance.

## What generates the choice

Fix `n ≥ 0` and number commands from zero. Use the same program for
both input tapes.

| Tape | Fate |
| --- | --- |
| `(01)^(2n) 1` | Empty after command count `6n+4`. |
| `(01)^(2n) 10` | Writes forever. |

Every original `01` executes an actual phase-one write of `0` on both
runs. The final input high writes `10` in phase zero. After those writes
the tapes are `0^(2n) 10` and `0^(2n+1) 10`. The extra zero switches the
phase in which the generated high is consumed.

| Completed commands | Finite run | Productive run |
| ---: | --- | --- |
| `6n+1` | `10` in phase 1 | `010` in phase 1 |
| `6n+2` | `00` in phase 0 | `10` in phase 0 |
| `6n+3` | `0` in phase 1 | `010` in phase 1 |
| `6n+4` | empty | `10` in phase 0 |

From here the productive pair repeats indefinitely. The last zero on
the finite run was written by the generated high. These are actual
command states on the moving Binary reader, with a unique duration for
each live transition. Command dates differ between the two rows.

## The common region and its limit

Choose the singleton-zero layout or the empty layout. With Binary age
`A` and finite input `w`, the physical opening time `T` is respectively

```
11 (A(6n+3, 0) − A(0,w))
11 (A(6n+4, ε) − A(0,w)).
```

Both companion boards have the same patch interval starting at site 9,
fixed periodic exteriors and an eleven-tick strobe. The installer uses
the size parameter and the initial age of the supplied tape. At either
opening both runs have completed the original writes and reached
command `6n+2`. The productive run is inside its first regeneration
of the live pair.

For **every** tick `t ≤ T` the rows agree strictly west of

```
142 + 72T + 32t.
```

In that common region, no pattern can certify future silence against all
changes farther east. The ordinary finite run is already a counterexample
to any such certificate on the productive row. At `T` the agreement
continues through the 17-bit key right up to the physical tap
`p = 159 + 104T`. Both rows and every other continuation obey the same
dichotomy. Keeping the common prefix and setting `p` low preserves the
heartbeat forever. Setting it high breaks the clock. Thus on the quiet
contact row the least prefix that guarantees protection ends at `p`.

The active gate sends precisely at the selected logical launch. In the
empty layout this is the first empty tape, with no legal move. In the
other layout it is the unique remaining singleton zero. At site 2 the
first missing high occurs at `314 + 209T`, after actual exhaustion in
either case. Waiting for two consecutive lows is also exact. Neither
detector uses a date, a queue parse or a moving probe.

For a separate diagnostic change only `p` at tick `T`. The active
detector then follows the entire silent trace. The flip rules out every
empty parse in the empty layout and every false-head parse in the
singleton layout. The reverse change on the productive contact causes
the clock to break.

## Limits and checks

The common-region result concerns a growing **western** half-line.
The initial eastern data and the inverse-fitted strip can differ. The
input words themselves reveal the outcome. This construction does not
remove advance preparation of a single opportunity or establish a
universal detector for unknown-time queue exhaustion.

| n | Last zero T | Empty T | First missing high from empty launch |
| ---: | ---: | ---: | ---: |
| 0 | 517 | 781 | 163543 |
| 1 | 38115 | 55011 | 11497613 |
| 2 | 2502467 | 3583811 | 749016813 |

`Tide.writes`, `crossing`, `protection`, `placed`, `emptiedAt` and `detection`
cover the unbounded family. The Python replay independently checks both
shortest layouts on both inputs, with and without the contact flip, through
the corresponding alarm tick. The all-time claims use the Lean proof.

```sh
lake build Rule30.CouplerTideResult
python3 -m research coupler_tide 0 --replay
python3 -m unittest discover -s tests -p 'test_coupler_tide.py'
```
