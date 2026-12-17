# Repeated sampling of a live exterior in Rule 30

`Rule30.DoubleTapeSensorCounter` puts a physical branch inside
the [stationary carry receiver](../beacon/README.md). At the
entry date T, the source's two-counter result arrives at site zero.
Every round thereafter the receiver reads **eight cells of the
actual evolving exterior** before deciding whether to issue the
positive answer again. It computes

```
q[0]     = source result
v[n]     = sites 31 through 38 at tick T + 91673*n + 91617
q[n + 1] = q[n] AND mask[v[n]]
```

Site 31 is the low bit. The 256-bit mask has 115 set bits.

```
5453544354575646545354435457565654535443545756465457544354575457
```

Two fixed contiguous patterns at sites −105672 through +1 read
the active and stopped states. The entire trajectory has these
properties, proved in Lean in the `Dispatch.Sensor` namespace.

* `Report.rises` and `Report.falls` give exact all-tick event sets.
  Exactly one pattern appears at each `T + 91673*n`. Neither
  pattern appears at any other date, including before T.
* `Report.accepts` equates eventual detection of the active word
  with the two-counter result. `Report.halts` gives eventual
  detection of the stopped word iff the result was negative or
  some live byte was rejected. Once stopped, the receiver stays
  stopped, with a fresh detection every period.
* `Report.upper` permits an arbitrary change to the initial
  row at **all sites above T+1**. The lower controller, arrival
  time, and source result are unchanged. Later bytes can differ.
* `Ready.branch` proves a one-site counterfactual for **every**
  active turn. Flipping one of sites 31, 32, 33 or 34 just after
  sampling reverses the next state. The full lower controller
  and true guard return intact in both cases.
* `timed`, `terminal`, `six` and `paired` use the same source
  scopes as the original beacon. `external_six` combines arbitrary
  exterior data with the six-label halting equivalence.

## Physical mechanism

The A register runs for 1314 ticks, including a physical carry at
tick 1211 and site −936. A delay of 6681 ticks and fourteen
5973-tick geometric returns bring the command to site 22 at tick
91617. Its nine-site prefix at that point is 259 for a live one
and 238 for a zero. `Ready.port` derives these values from the
actual final geometric operation. The input to the sensor occupies
the next eight cells.

The first new instruction has width 63, duration 46 and low bits
3239086350298287411. The proof tracks the known width at each
tick. If the last known cell is a one, the OR in Rule 30 conceals
one unknown neighbor. For the 46 ticks preceding the output, the
two boundary rays agree for both commands and every upper
continuation. Hence the lower program is restored even on an
unexpected answer. A second instruction of width 15 and duration
10, with low bits 13515, restores the true guard and sends the
bit to site zero. The resulting period 91673 is prime. The same
nonconstant clock columns as in the beacon exclude all false dates.

The branch is causal. The compiled lower half is the fixed point
of one tape constructor, independent of the observed byte stream.
The input is ultimately periodic to the west and blank to the east
for the standard source and finite exterior edits. Arbitrary
external words may be used if the eastern tail is unrestricted.

## Exact finite replay

```sh
make preload_fast orbit_fast
python3 -B -m research double_tape_sensor 0 --cycles 2 --edit 0
python3 -B -m unittest discover -s tests -p 'test_double_tape_sensor.py' -v
lake build Rule30.DoubleTapeSensorCounter
```

The example reports the original X = 0 one-step halt at tick
65024. Byte 80 continues the flag and byte 64 retires it. The
positive detector therefore fires at 65024 and 156697, and the
negative one at 248370. One physical change at the first probe
moves retirement to 156697.

The separate test installs the same short five-state computation
three times, with entry at T = 8128. The rows agree at every
initial site through T+1. The only eastern edits are shown below.
Both detectors are checked on every tick through T + 2 periods.

| Initial extra one | Two raw bytes | Three states |
| --- | --- | --- |
| none | 80, 240 | 1, 1, 1 |
| T+3 | 64, 12 | 1, 0, 0 |
| T+4 | 80, 64 | 1, 1, 0 |

This is a recurrent conditional register with a physical veto.
The incoming byte sequence need not be precomputed. Realizing a
particular unbounded sequence from an encoded counter process
and feeding both successor branches back into writable counter
storage are still open.
