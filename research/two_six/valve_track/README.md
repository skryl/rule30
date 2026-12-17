# Two-counter feedback with unit-speed probes

A single temporal word on the deepest protected Rule 30 tap
detects an exact return of every protected bit. This gives a
different solution to the [routed comparator's motion
obstruction](../valve_mux/README.md). The writer can wait while
its probes move west in the frame of the advancing right edge.
It reads the next instruction on the actual accepted row.

`Rule30.Two.Six.Valve.Track.physical_iff` gives a halting
equivalence from the same finite [stationary loader](../valve_loader/README.md)
row. `Track.visible` gives the exact stopped predicate after
each completed two-counter step. The alarm is a measured bit
on a unit-speed path. Its recognition still requires external
control. Probe movement, communication, command logic, tap
addresses and exponential-length temporal comparisons remain
outside Rule 30. No mechanism in this result routes those
signals back through the automaton.

## One site detects the entire phase

At tap `i`, the temporal signal `x` has antiperiod `P = 2^i`.
The second half of each cycle complements the first. Two
length-`P` windows agree exactly when their starts differ by a
multiple of `2P`.

For the forward implication, window equality propagates forever
by complementation. If the separation were a multiple of `2^j`
with an odd quotient and `j ≤ i`, repeating it `2^(i−j)` times
would return the bit after an odd number of antiperiods. This
is impossible. The reverse implication follows from period
`2P`.

At a successful tick `a`, record the forward word `[a,a+P)`.
At any later candidate `b ≥ P`, compare it to the complement
of the trailing word `[b−P,b)`. The predicate is available
**before reading the candidate row**. All tests use the same
one moving tap. At protected width `w > 0` use tap `w−1`,
giving a reference of length `2^(w−1)`. At width zero the empty
word always matches.

`Anti.iff`, `Anti.detect`, `causal` and `Valid.align` prove
these claims. `tight` shows why the general antiperiod argument
alone cannot lower the window bound. The periodic word consisting
of `P` zeros followed by `P` ones has identical windows of every
shorter length at starts zero and one. The actual Rule 30 taps
may allow shorter tests.

## An online scanner with two walkers

At the start of a search both probes are at the last discovered
tap, initially the marker at offset 14. One watches the clock.
The other observes the neighboring candidate to the west. Each
clock pulse compares the candidate against its value on the
previous pulse. If they agree, move on to the next candidate.
At the first difference the second probe has reached the new
tap. Its latest pulse interval gives the exact length of the
new clock word.

If the gap is `g` cells, the first probe now takes `g` ticks to
catch up. The second continues recording at the new tap. At
handoff, the most recent interval gives the phase word for
the next search. At width `i` the total elapsed time is
`g · 2^i + g`. This is a derived duration. The controller
uses pulse comparisons and the observed catch-up distance.

`Sound.find`, `Sound.more`, `Found.unique` and `exists_line`
give unbounded discovery. `speed`, `scanning`, `recorded`
and `handoff` prove that the two probes can cover every needed
sample at speed at most one cell per physical tick. The
candidate needs radius one.

## Requests and feedback

The stationary key arrives at site −3. Load its protected bits
serially. Each successful one-bit extension doubles the previous
reference length, starting with a one-bit word. A final three-bit
sentinel check leaves the width unchanged. A normal write checks
six targets and protects three new bits. Its newest protected
tap is one of the target sites, where the next reference is
eight times as long as the previous one.

The writer waits for the physical arithmetic samples, completion
of its previous reference, and discovery of all requested taps.
It then allows the distance from the marker to the deepest known
tap plus two ticks for travel. After refilling the trailing
window, accept the first phase hit with the requested targets.
`Move.bound` places this strictly within `2^(w+n)` ticks of
launch for protected width `w` and `n` targets. The exponent
enters this time bound only. A launch can be delayed arbitrarily
without losing any previous log bit.

At acceptance latch the operands immediately. Around the first
digit the stationary echo supplies the branch bit one or two
ticks later. The 17-cell arithmetic head supplies subsequent
digit results. The final write simultaneously opens the next
command and reports the current alarm.

## Physical sensor allocation

| Role | Number | Maximum radius |
| --- | ---: | ---: |
| Scanner and candidate | 2 | 1 |
| Phase lock and six targets | 7 | 0 |
| Two operands, also serving the next command and echo | 6 | 2 |
| Alarm | 1 | 0 |
| Moving arithmetic head | 1 | 8 |
| Stationary loader | 1 | 0 |

In the moving frame each sensor can stay put or move one
cell west per tick. In physical coordinates these moves are
one cell east or stationary. Every writer destination moves
weakly westward. The seven comparison lanes are assigned the
last seven available indices, clipping at zero for short
prefixes. The operand indices advance by three per digit,
then continue into the next record. The alarm advances when
writing the next control block.

`Fleet.Journey.realized` gives paths for every finite schedule
and `Fleet.routes` builds such schedules by induction over
controller runs. Each added leg preserves all old samples.
`Fleet.Serves.test`, `record`, `operand`, `echo` and `flag`
connect the path samples to the reads. `Fleet.Replay` certifies
the comparator trials and captures on the fourteen writer paths.
`Track.Fired` reads their alarm lane. The count of eighteen
combines those paths with the independently proved scanner
paths, the fixed moving head and the stationary input. This
counts sensors only. It imposes no locality constraint on their
external communication and supplies no finite bound on external
storage.

## Verification and replay

```sh
lake build Rule30.TwoSixValveTrackResult
python3 -m unittest discover -s tests -p 'test_two_six_valve_track.py'
python3 -m research two_six_valve_track
python3 -m research two_six_valve_track --halt
python3 -m research two_six_valve_track --finish --max-rays 28
```

The scalar detector uses a rolling queue. The longer replay
batches columns of the physical strip and searches those
actual streams for the next trailing word. It checks the
fourteen travel distances and recording intervals at every
request. The simulator can hold more samples than the controller
because it replays intervals in blocks.

| Program from zero counters | Boot | Header accepted | Reference bits | Alarm |
| --- | ---: | ---: | ---: | ---: |
| Increment X and loop | 22665 | 26289289 | 262144 | 0 |
| Halt | 32043 | 12005675 | 262144 | 1 |

The full increment replay reached 28 taps and accepted at
tick 938026121. Its next command was another increment, the
digit count was two and the alarm was zero. The new writer
reference had 16777216 bits.
