# Bounded simultaneous reads for two-counter feedback

The [stationary loader](../valve_loader/README.md) and
[online scout](../valve_scout/README.md) work with **four probe
ports per comparison line**, independent of the protected log
length. One line discovers taps. Another prepares the program,
synchronizes or writes. The phase-by-phase allocation below uses
at most 23 Rule 30 samples per physical tick including the arithmetic
head, the two lines and all operand and branch reads.

The controller is external. It still needs growing phase and
delay registers, the program and command logic, a map of discovered
sites and addressable probes. The scanner can walk between candidate
sites at unit speed. The other probe addresses can jump. For this
specific direct comparison protocol, fixed-radius unit-speed walkers
cannot replace those jumps in bounded number. This leaves the
autonomous Rule 30 simulation problem open.

## A sparse comparison line

At width `i`, a potential match enters on every admitted tick.
A gate at level `j` reads its tap only when all earlier comparisons
passed. Calibrated taps have the following phase property. Simultaneous
return of the first `j` phases requires a multiple of `2^j` elapsed
ticks. This remains true with each reference and its later tests
offset by the same level-dependent delay.

Choose increasing virtual slots `d_j`, starting at zero. Skip any
slot congruent to an already chosen `d_k` modulo `2^k` for `k ≥ 2`.
The rejected fraction up to any finite cutoff is at most one half
by summing the bounds for these moduli. Hence `d_j ≤ 2j`. The
first slots are

```
0 1 2 3 4 5 7 8 9 12 13 15 16 17 21 23
```

Use delay `s_j = floor(d_j/2)` physical ticks, with the low bit
of `d_j` selecting one of two ordered substeps. Two requested
levels `2 ≤ j < k` in the same substep would force their delays
to coincide modulo `2^j`, contradicting the slot construction.
The two lowest levels have dedicated ports. Each remaining substep
needs at most one other port. Since `s_i ≤ i`, padding the output
by `i − s_i` preserves the previous latency of `i` ticks.

`Panel.causal` and `Panel.unique` ensure that the probe choices
use only earlier samples. A same-tick second read may depend on
the first. `Panel.sparse`, `identical`, `writer` and `oscillator`
verify the routed comparison, the original writer pulse and every
tap-discovery pulse. The proof includes unsuccessful ticks and
cold startup.

## Loading without a wide simultaneous key comparison

For a key of length `K = i+3`, start when the stationary key has
arrived and the first `i` taps have been discovered. Compare one
new key bit at a time. After a match, the reference for level
`j` comes from the same target channel delayed by `j − s_j`.
Each extension takes at most `2^(j+1)+1` ticks. The last three
tap discoveries take at least `7·2^i+3` ticks, enough to finish
all extensions even with the initial wait for the stationary key.

Once all taps are ready, directly compare just the three sentinel
bits and use the prepared line for the protected prefix. `Boot.first`
gives the exact first full-key match with the original readiness
deadline. `Start`, `Write`, `Flow` and `Dispatch` store only the
new reference. `Run.forward` and `Run.back` preserve labels,
record positions, widths and ready times in both directions.
`Mux.correct` gives the exact stopped predicate at every completed
instruction and `Mux.equivalent` gives the halting equivalence
from the same finite input row.

## Current-row sample allocation

The scout always fits four comparator ports and two adjacent
candidate sites. The controller uses one of the following sets.

| Active phase | Additional sites | Maximum |
| --- | --- | ---: |
| Stationary input | Site −3 | 1 |
| Serial key preparation | Four comparison ports and one target | 5 |
| Key synchronization | Four comparison ports, three targets and five command sites | 12 |
| Arithmetic setup | Moving head from −2 through 14 | 17 |
| Write | Four comparison ports, six targets, six forwarded sites and moving site −2 | 17 |

The six forwarded sites cover two base-six operands, or five
branch sites and one alarm bit. The branch sites are the offsets
−2, −1 and +1 around the low tap and the next two taps. The first
two offsets also supply the one- or two-tick stationary echo. New
phase bits reuse the target or candidate channels. During arithmetic,
the initial 17-cell image determines the three sample times. The
last low-bit sample can coincide with writer launch. The earlier
samples occur before launch by `ALU.timing`. Control-only writes
have no arithmetic sample, so the diagnostic header replay can use
that spare port for the early alarm.

`Budget.limit` certifies the 23-entry cap of the combined address
list. `Budget.scout`, `input`, `head`, `query`, `target`, `operands`
and `command` prove the current-row support of its individual reads.
`Armed.delay`, `Write.armed` and `Start.armed` let the selected
buffers start at the current request, even if the scout has already
found the taps for many later requests. The table is an allocation
argument using these lemmas. `Mux.equivalent` itself concerns
accepted observations and makes no hardware cost claim.

## Motion restriction

In the frame moving east one cell per tick, a unit-speed walker
can never move east. For a candidate starting at offset `j` at
width `i`, the path `j − floor(t/2^i)` visits each candidate on
the correct pulse. Its radius-one window also sees the previous
candidate. `Walk.mobile`, `covers_interval` and `handoff` include
the delay-register samples and the transition to the next search.
The operational walker can advance on the line's pulses.

For the comparison requests during the first period, the tick

```
2^i − 2^j − i + s_j
```

requires level `j` for every `2 ≤ j < i`. These dates decrease
strictly with `j`, while larger tap indices lie strictly farther
west. Chronological service therefore requires visiting these
sites strictly eastward in the moving frame. Each fixed offset of
one walker can serve at most one of the displayed requests.
`Walk.lower` proves `i−2 ≤ n·(2R+1)` for a fleet of `n` walkers
of radius `R`. This restriction covers direct service of this
request trace. A different protocol, local storage or prediction
could evade it.

## Verification and replay

```sh
lake build Rule30.TwoSixValveMuxResult
python3 -m unittest discover -s tests -p 'test_two_six_valve_mux.py'
python3 -m research two_six_valve_mux
python3 -m research two_six_valve_mux --halt
python3 -m research two_six_valve_mux --finish --max-rays 28
```

`Panel.tick` uses a live tap callback and delay queues. The longer
replay generates time columns of a finite moving projection for
speed, masking samples by actual requests and checking for port
collisions across block boundaries. The columns are simulator data.
The tests compare the scalar gate recurrence and the batched output
and check exact agreement with the original controller.

| Program from zero counters | Prepared | All key taps | Boot match | Header match | Alarm |
| --- | ---: | ---: | ---: | ---: | ---: |
| Increment X and loop | 5267 | 14710 | 22665 | 26289289 | 0 |
| Halt | 5429 | 24182 | 32043 | 12005675 | 1 |

The full increment replay accepted at tick 938026121 and was ready
at 938026146 with 28 taps, two digits and alarm zero.
