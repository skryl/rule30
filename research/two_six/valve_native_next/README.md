# One walker predicts two DECY decisions

The standard [one-label DECY launch](../valve_native/README.md) admits a
three-sample reader for the first **two** commands. It works for any
initial X and Y, including empty counters. The first raw signal physically
controls the later pair.

Let `t` denote the first completed load on the ordinary DECY seed.
Depth counts westward from the moving right edge.

| Tick | Absolute site | Depth | Role |
| --- | --- | --- | --- |
| t+27 | t+19 | 22 | First decision |
| t+153 | t+141 | 26 | First bit of the second decision |
| t+193 | t+179 | 28 | Last bit of the second decision |

The first bit is high exactly when Y is positive. The later word
is `01` exactly when Y is at least two. High on the first sample and
`01` on the later pair select the corresponding division-by-three
sweeps. Each other reading selects identity.

The first signal and later word are causally linked. Set only the
first decision cell to `b` at tick `t+27` and continue Rule 30. The
later pair is `01` **if and only if `b` is high and Y is at least two**.
All other cells of that intermediate row remain unchanged. The
counterfactual experiment tests the later word. It makes no promise
about the validity of the edited log.

One walker starts at site 14 and moves by at most one physical site per
tick. The same path also visits both additional
[priority gates](../valve_native_priority/README.md) at offsets 51 and 97.
The path changes in response to the external load pulse. All three DECY
samples arrive before the first scheduled write. They predict both
commands from the initial load. They do not read a new record between
the commands.

The verified replacement runs the two physical choices through the
original writer. It yields exactly the same first two updated records
and every later checkpoint of the ordinary loop. After those two choices
the ordinary command decoder resumes. Probe motion, the two-bit word
comparison and the writer are external. A repeatable native command
source for fresh records remains open.

## Why a finite check covers arbitrary counters

The first two base-six digits of `2^X 3^Y` determine its residue modulo
36. Exactly sixteen residues occur. The set contains 1 and is closed
under multiplication by 2 and by 3. The proof also handles the special
one-digit input, where the second field is the sentinel.

For each case the first thirteen loaded bits force the first thirty
physical cells at the edge. The proof computes the thirteen tap
positions, proves that the block repeats after 8192 ticks and checks the
unique matching phase. The rest of the source and the actual load date
can be arbitrarily large. Sixteen bit-parallel lanes keep the checks
small. Lean proves the correspondence between each packed lane and its
own ordinary Rule 30 trajectory.

## Verification

Except for the generic [fixture](../../../Rule30/TwoSixValveNativeFixture.lean)
in `Rule30.Two.Six.Valve.Native`, names are in
`Rule30.Two.Six.Valve.Native.Next`.

| Module | Result |
| --- | --- |
| [Next](../../../Rule30/TwoSixValveNativeNext.lean) | `cases_exist` and finite launch data |
| [Source](../../../Rule30/TwoSixValveNativeNextSource.lean) | `counters`, `encodes` |
| [Packed](../../../Rule30/TwoSixValveNativeNextPacked.lean) | `Batch.Tracks.after`, `Batch.launch_tracks` |
| [Table](../../../Rule30/TwoSixValveNativeNextTable.lean) | `rightmost`, `period`, `used` |
| [Gate](../../../Rule30/TwoSixValveNativeNextGate.lean) | `loaded`, `Signals.gate`, `locations` |
| [Walk](../../../Rule30/TwoSixValveNativeNextWalk.lean) | `speed`, `commands`, `priority`, `on_time` |
| [Run](../../../Rule30/TwoSixValveNativeNextRun.lean) | `pair`, `equivalent`, `records` |

```sh
lake build Rule30.TwoSixValveNativeNextRun
python -m research two_six_valve_native_next --x 0 --y 2
python -m unittest discover -s tests -p 'test_two_six_valve_native_next.py'
```

The example loads at 1441485. The three readings are `1, 0, 1`.
Forcing the first to zero suppresses the later `01` signal.
