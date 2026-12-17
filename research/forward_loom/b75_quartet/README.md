# A stationary Rule 30 listener for four high pulses

[Lean verifies](../../../Rule30/ForwardLoomB75QuartetTrack.lean) one fixed
Rule 30 receiver for the two-counter interpreter. It listens at site
−8 and reports at a stationary word. Given the high Walker arrivals,
that word appears **if and only if the machine halts**. It can be
checked on every tick, including startup and the intervals between
arrivals.

The same reader still supplies the input. [Walker](../spur/README.md)
tracks a moving site and time, checks genuine Queue bits and selects the
high ones. Each selected bit causes a single-cell intervention in this
second Rule 30 circuit. An autonomous connection between those orbits
is still missing. This is a conditional halt detector. Universality
remains open.

## What the circuit does

The [four-high test](../../track_chime/overview/README.md) characterizes halting by the timing
of four consecutive high samples. The first high must have residue
26 or 6 modulo 35. The next three must have residues 23, 26 and 23.
Gaps can be arbitrarily long. Low commands cause no input to the
listener. Silence preserves the partial match.

A clock return takes `N = 524,288` ticks. Every Walker read date is
divisible by N for these programs. To align the free-running clock, use
one constant shift computed from the initial encoded tape `v`.

```text
r     = 11 × (1 + Queue.body(v)) mod 35
shift = N × ((32 × r) mod 35)
```

This works because N is 23 modulo 35 and 32 is its inverse.
The shift is less than 18,350,080 ordinary ticks. It never depends on
the result of the computation.

For each **high** read at date D, set `t = D + shift` and raise the
normally low cell at site −8 for the update from tick `t + 19`.
At every other tick apply ordinary Rule 30. No external action writes
the phase, match state or result.

The [exact response theorem](../../../Rule30/ForwardLoomB75QuartetAlarm.lean)
applies to *every* subset of aligned pulse dates. The fixed 4,580-cell
[Strike word](../b75_strike/README.md) at sites −4,976 through −397
appears exactly at ticks `t + 978` where t completes a matching quartet.
All other alignments are excluded. No outside triple test, phase counter
or timing filter is needed to read the answer.

## Four physical states

Each state records the longest suffix of the high-pulse history which
could still begin a quartet. A match can overlap the next one. For
example, the last two highs 26 and 23 of a completed quartet also begin
a new match.

| Pulse residue | State 0 | State 1 | State 2 | State 3 |
| --- | --- | --- | --- | --- |
| No pulse | 0 | 1 | 2 | 3 |
| 6 | 1 | 1 | 1 | 1 |
| 26 | 1 | 1 | 3 | 1 |
| 23 | 0 | 2 | 0 | **2 and report** |
| Other | 0 | 0 | 0 | 0 |

The states use [Holly Nine](../../hidden_tile/holly_nine_return/README.md) phases
5, 6, 8 and 1. A spin, command 316512 and four spins expose the pin six
ticks into that command. The four quiet outcomes have phases 4, 0, 6
and 3. The four raised-pin outcomes have phases 2, 1, 5 and 8.
All eight outcomes are distinct and preserve the whole western
continuation. Only at residue 23 does another spin precede the launch.
It sends the last raised-pin outcome to phase zero, causing a missing
high at site −881 and the exact stationary word.

Four fixed control sequences of 34 further flights implement the table.
They are selected by position in one repeating western program.
The 35-slot clock cycle is 18,350,080 ticks. A single periodic western
exterior and blank east suffice for the receiver, independent of both
the interpreted program and its initial counters.

## Verification

[Chart](../../../Rule30/ForwardLoomB75QuartetChart.lean) and
[Pin](../../../Rule30/ForwardLoomB75QuartetPin.lean) verify the admission gate.
[Program](../../../Rule30/ForwardLoomB75QuartetProgram.lean) and
[Turn](../../../Rule30/ForwardLoomB75QuartetTurn.lean) cover each response and
its full time interval. [Supply](../../../Rule30/ForwardLoomB75QuartetSupply.lean)
and [Install](../../../Rule30/ForwardLoomB75QuartetInstall.lean) build the fixed
western program. [Input](../../../Rule30/ForwardLoomB75QuartetInput.lean)
specifies the single-site interventions.
[History](../../../Rule30/ForwardLoomB75QuartetHistory.lean) verifies the
four-state interpretation. The final theorem is
`Rule30.ForwardLoom.B75.Quartet.fixedReceiver`.

```sh
make orbit_fast preload_fast
python -m research forward_loom_b75_quartet 01 --start 3
python -m research forward_loom_b75_quartet 1 --start 3 --slot 1 --short --scan
python -m unittest discover -s tests -p test_forward_loom_b75_quartet.py
```

The first example starts with a three-high partial match already stored.
After one quiet interval and one pulse, the marker appears at tick
525,266. The raw replay checks a 1,048,576-tick cone with one edit.
Short mode runs the launch only. The optional scan checks the vertical
companion up to the limit of that cone. The tests cover all 32 launch
cases, overlapping matches and separate timing replays of the eight-rule
source. The unbounded claim comes from the Lean proof.
