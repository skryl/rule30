# Distinct raw inputs and an observer that starts from scratch

[Seed](../../../Rule30/TrackSeedResult.lean) uses a literal input patch of
2n+5 bits for an n-bit tape. There is no preliminary Rule 30 evolution
and no table of premarked stations. The two compared signals come from
different samples of the same raw run. The receiver starts itself by
reading the actual time-zero data bits.

The [separation theorem](../../../Rule30/TrackSeedDistinct.lean) guarantees that
distinct inputs never share any complete future row, even up to translation.
This removes an obstruction affecting the [Cable](../cable/README.md)
installation.

**The stop remains external.** The observation channels, flags,
startup counters and stationary receiver use auxiliary state.
The separation result does not exclude shared local patterns or
prove a raw Rule 30 alarm. The theorem concerns the event protocol,
without certifying the replay code or an auxiliary local automaton.

## Why change the input?

Cable's raw rows are all different dates on one orbit at fixed lab
coordinates. If any row predicate ever succeeds after a later start,
it also succeeds after every earlier start. This applies even to a
predicate that sees the entire row and recognizes arbitrary finite
future behavior.

[Lean checks](../../../Rule30/TrackSeedNested.lean) a counterexample to this
kind of recognition on the old rows. For the one-rule program that
appends `1` on a high, the earlier start `1` loops and the later
start `00` halts. Cable's auxiliary receiver used its installation
markers and the moving tip, so this does not contradict its theorem.

## A literal patch

Set K = n+2. Both exteriors are blank. Put ones at −K and K. Put
tape bit i at −i, starting at i = 0. Every other cell starts low.
For example the tape `01` gives the following row.

```
site    −4 −3 −2 −1  0  1  2  3  4
bit      1  0  0  1  0  0  0  0  1
```

The leftmost pair starts as `10`. After any positive number of
ticks the leftmost pair of a nonempty finite row is `11`. Each row
in this family has symmetric support endpoints, so two equal rows up
to translation have zero translation. Rule 30 can also be inverted
uniquely from the east on finite rows. Removing common evolution
steps therefore forces the initial bits and elapsed times to agree.

## Discovering every station on one run

Start a westward sweep on each positive generation a from the eastern
tip at K + a. After m ticks inspect the adjacent pair ending at
K + a − m. Compare it with the earlier pair ending at K − m on
generation m. The latter travels east for a ticks on the observation
channel. Both pairs are actual Rule 30 samples.

The first mismatch ends the scan. The [folding identity](../../../Rule30/TrackSeedFold.lean)
follows from the rightmost difference moving one cell east per tick.
It works for the entire finite seed, including arbitrary tape data.
Each completed packet continues west to site zero and arrives at
K + 2a.

All occupancy flags start clear. Each first mismatch at a depth
marks that depth. Count already occupied shallower depths modulo
three during a sweep. The resulting flags are exactly [Cable's two
flags](../../../Rule30/TrackSeedMessage.lean).

* High means the number of factors of two in a is divisible by three.
* Fresh means a is a power of two.

The [scope theorem](../../../Rule30/TrackSeedScope.lean) makes an important
limitation precise. Once aligned by packet number, these two flags
are identical on every input. They provide timing. The startup
selection carries the input-specific information.

## Choosing the first packet

At site −i prepare one counter from the actual input bit there. A
low bit selects index four and a high bit selects index six, counting
from zero modulo eight. A selected packet advances to the next counter.
Every packet also advances along a parallel unfiltered wire. Each hop
takes one generation.

After n stages the first selection opens the ordinary stationary
receiver at −n. It receives that packet and then every unfiltered
packet. The [startup theorem](../../../Rule30/TrackSeedBoot.lean) proves the
first packet has age 1 + body(tape), where the body is the octal
number with earliest digit first, four for low and six for high.
Two distinct tapes always select distinct ages. No counter has to
store this age. The auxiliary layout still uses the tape length to
place the counters, the tip and the receiver.

All subsequent commands use the [stationary divider and reflection
protocol](../cable/README.md). An output travels n further sites east to
lab coordinate zero. For every nonempty tape and cyclic program, the
eventual output is equivalent to halting. On the fixed eight-rule
interpreter, every encoded halting two-counter input has exactly one
output time. Every nonhalting input has none.

## Replay

```sh
make orbit_fast
python -m research track_seed
python -m research track_seed --literal --until 500
python -m unittest discover -s tests -p 'test_track_seed.py'
lake build Rule30.TrackSeedResult
```

The scalar and accelerated runs agree through 66,000 generations
for cyclic rules `0` and `10`. All dates below are raw generations.
The short tests also compare copying each westward packet hop with
skipping the inert part of the journey.

| Tape | Receiver opened at −2 | First generated read at −4 | Auxiliary output at zero |
| --- | --- | --- | --- |
| 01 | 112 | High at 5128 | 65554 |
| 11 | 116 | Low at 39688 | None through 66000 |
