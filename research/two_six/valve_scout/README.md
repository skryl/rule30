# Online discovery of the two-counter rays

`Rule30.Two.Six.Valve.Scout` runs a second line of travelling
equality tests beside the [writer](../valve_pipe/README.md).
It discovers the actual sensor positions from the physical
orbit. No list of addresses, period enumeration or growing
return timer is supplied to the controller.

This is a reduction in **external control**. The two lines of
gates, phase registers, signal routing and program execution
remain outside the automaton. Their storage grows with the
number of written digits.

## One new address

Start with no gates and the rightmost one at coordinate 14
in the moving frame. The empty line pulses every tick. With
`i` discovered sites, drive the line with constant true. Its
pulse occurs once every `2^i` ticks. On each discovery restart
the line with one initial pulse.

1. Sample the site immediately west of the last discovered one.
2. Wait for the next pulse and compare the same moving site.
3. If equal, move one position west and take a fresh sample
   on this pulse. Otherwise record this position and latch
   its current bit as the phase of a new gate.

The search retains one candidate bit and reads at most two
neighboring candidate cells on a pulse. The existing gates
continue to read their own moving cells. A full return of the
earlier sites preserves all cells east of the next tap and
flips the tap itself. Starting east of it makes the first
difference decisive.

If the gap is `g` positions, the search takes exactly
`g ⋅ 2^i + 1` ticks including the new latch. This is a derived
time bound. The comparison loop never computes it.

## Allowing late writes

A letter request needs all taps through the new three-bit
sentinel. The writer waits until its own setup and the
discovery of those six positions are both finished. It then
accepts the first matching pulse. This changes the dates
relative to the pre-calibrated writer.

Every legal request eventually matches, even after an
arbitrarily long delay. Its acceptance preserves the older
log, appends the target and restores the sentinel. All
positions needed to deliver the operands, echo and alarm
have already been discovered by that accepted tick.
The arithmetic packets and instruction selection are still
measured on the same trajectory.

## Verification

Build with `lake build Rule30.TwoSixValveScoutMarker`.
Names below are in `Scout`.

- `Sound.period`, `Sound.find`, `Sound.more`, `exists_line`
  and `Found.taps` cover the streaming search and every index.
- `Found.line` and `Found.hit` prove equivalence of the mapped
  and abstract writer gates. `eventual`, `accepted` and
  `Ready.write` prove progress with delayed discovery.
- `Ready.choice`, `Ready.flow`, `Encodes.step` and `program`
  connect the actual operand probes, stationary echo, arithmetic
  and recovered table.
- `Reach.unique`, `runs` and `Reach.report` give the single
  execution and exact alarm at every accepted instruction.
- `installed` uses the same finite installation as Grid.
  `equivalent` allows every calibrated board carrying the
  17-cell head. In particular, `single` uses just one marker
  when a program and initial key are supplied to the external
  input synchronizer.

The synchronizer expects a known raw input key in these theorems.
The single-marker form in particular has no program stored in
its initial Rule 30 row.

## Replay

```sh
python3 -m research two_six_valve_scout
python3 -m research two_six_valve_scout --marker
python3 -m research two_six_valve_scout --finish --max-rays 28
python3 -m research two_six_valve_scout --halt --finish --max-rays 28
python3 -m unittest tests.python.two_six.test_two_six_valve_scout
```

The two subscribers process the same trajectory in batches.
The search can pause in the replay while the writer catches
up. Their operational streams agree on every overlapping
physical tick. The replay clips at 96 moving sites by default,
and fails explicitly when the next probe is outside the
supplied extent. The marker mode avoids even the original
pilot encoding.

| Single-label input on the stored installation | Boot | 28th tap ready | Full match | Full ready | Alarm |
| --- | ---: | ---: | ---: | ---: | ---: |
| Increment X and loop | 30,089 | 682,643,333 | 942,516,617 | 942,516,642 | 0 |
| HALT | 15,915 | 525,498,757 | 583,701,035 | 583,701,060 | 1 |

Both examples begin with zero in both counters. The full runs
use 73 and 64 candidate comparisons respectively. The tests
check the scalar Rule 30 updates, independent tap calculations,
and the absence of an offline address or phase oracle during
the live scan.
