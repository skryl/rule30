# A live head admits two independent streams

This extension of the [three-write station](../radix_triple/README.md)
keeps the old head until the last gate. A high head admits two new
digits. A low head suppresses both and the gate output, even when
both incoming literals are high. Every gate result passes through
two deletions and controls the next productive visit. **Empty stays
empty for every future pair of input streams.**

The Lean simulation covers ordinary cyclic tag programs with 3d
appendants for any positive d. The station still holds three bits.

## Independent data and fixed operations

Choose a four-bit Boolean table F, indexed by 2u+v, and two binary
words X,Y of equal positive length d. Repeat both streams. At index
i, let u = Xᵢ and v = Yᵢ. The preloaded program contains one fixed
productive operation followed by two fixed deletions. For a given
table F only bit 14 of commands 73 and 230 in the productive block's
551-command suffix depends on the pair. Those two bits are u and v
respectively. Formula values, first failure indices and alarm times
are absent from the installation.

With a live head h the station writes three bits in order.

```text
A = h AND u
B = h AND v
C = h AND F(A,B)
```

The checked physical route retains h in a moving packet. It writes
A and B separately before computing C. The final gate receives the
actual writes, including deliberate one-site changes. The three
visits and the later enable can be followed at these fixed coordinates.
The origin is the start of a productive visit.

| Tick | Site | Reading |
| ---: | ---: | --- |
| 60,242 | 4,289 | Current high opcode bit h |
| 63,323 | 2,863 | Input u |
| 64,348 | 2,402 | Write A |
| 65,364 | 1,921 | Input v |
| 66,389 | 1,460 | Write B |
| 68,430 | 518 | Write C |
| 131,833 | 3,341 | C as third command |
| 135,926 | 1,460 | C as second write |
| 200,343 | 3,815 | C as second command |
| 203,422 | 2,402 | C as first write |
| 268,853 | 4,289 | C as next productive command |

At the following visit, changing only C from high to low suppresses
both following writes without changing either following input. The
return proofs include all three complete high/low command words and
the western continuation.

## Ordinary cyclic tag semantics

Let Lᵢ be the three digits u,v,F(u,v) with trailing zeros removed.
The corresponding cyclic tag program has rule triples
(Lᵢ, empty, empty). Its initial tape is 1. The appendants specify the
source interpretation. The Rule 30 board constructor uses the two
literal fields and a fixed physical gate, and the Python reference
forms the source appendants only after the raw replay.

On each productive visit the queue is 1 or empty. In the first case
it becomes Lᵢ. The two ordinary deletions leave 1 exactly when Lᵢ has
length three. Otherwise the queue becomes empty on one of the three
turns. In the empty case all writes are suppressed. The result covers
the full trajectory, including every observation after halting.

For any pair of periodic streams, there is also a second encoding
starting at the first opcode. It accepts the ordinary one-letter
inputs 0 and 1. The two rows differ only at site 4,289 and share
periodic exteriors. The first move takes 9,295 ticks from this start.
Input 0 raises its first alarm at tick 10,260.

## Exact first alarms

The all-tick statements use the fixed Holly spatial detector and its
vertical counterpart, an 18,080-tick word at site −850. A turn k
has its report at tick 69,537 k + 965. If all gates pass there are
no alarms. Otherwise let i be the first pair on which F is false.
The first alarm is on turn 3i+1+length(Lᵢ), and all later turns
also give exactly one alarm.

| Incoming pair | XNOR appendant | XNOR first failure | AND appendant | AND first failure |
| --- | --- | --- | --- | --- |
| 00 | 001 | Continue | empty | 3i + 1 |
| 01 | 01 | 3i + 3 | 01 | 3i + 3 |
| 10 | 1 | 3i + 2 | 1 | 3i + 2 |
| 11 | 111 | Continue | 111 | Continue |

**Lexicographic comparison.** XNOR stays quiet precisely when X = Y.
At the first mismatch, a larger X alarms on turn 3i + 2 and a smaller
X on 3i + 3, comparing from the first character. Thus raw digits
determine the first unequal position and which word is larger.

**Every positive first turn.** The AND installation accepts any number
of 11 pairs followed by 00, 10 or 01. This realizes each positive turn
from an ordinary unedited row. The data sequence can change the
periodic exteriors and the corresponding cyclic tag rule list.

**A single fixed quiet control.** Use XNOR on repeating 00. The source
orbit is 1 → 001 → 01 → 1. On productive turn 3m the writes are 001.
Changing only C gives the first alarm at 3m + 1. Changing only A gives
3m + 2, and changing only B gives 3m + 3. The proof for these diagnostic
edits includes all observation windows that cross the edit. These
edits require an external choice of site and time. The ordinary AND
and comparison runs above have no edits.

## Reproduction and scope

```sh
lake build Rule30.DoubleTapePentRadixTripleStreamHead
make orbit_fast preload_fast
python3 -m research double_tape_pent_radix_triple_stream 01 00 --scan
python3 -m research double_tape_pent_radix_triple_stream 10 11 --table 8 --scan
python3 -m research double_tape_pent_radix_triple_stream 01 01 --turns 4 --flip 0 4 --scan
RADIX_STREAM_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_triple_stream.py
```

Main proof entries in `Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst`
include `Visit.raw`, `Installed.intervene`, `Installed.force`,
`Carry.next`, `Schedule.Repeats.line`, `domain`, `Installed.alarm`,
`Compare.experiment`, `Release.arbitrary`, `Zero.experiment` and
`Head.experiment`. The Python tests run finite cones and the proofs
cover all time.

This is an unbounded family of three-slot simulations. The operation
layout stays fixed for each chosen table, while the literal fields
come from preloaded streams. The construction does not yet feed an
unbounded queue of newly written digits back to this station.
