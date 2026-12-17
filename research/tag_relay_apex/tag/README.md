# Seven live slots in a stationary cyclic tag register

The cyclic tag system `ε, ε, 011` runs on sixteen initial words on one
pair of periodic backgrounds. Every source step takes 17,380 Rule 30
ticks. The western instructions repeat in a group of three and do not
depend on any source bit. The head is always at site −619, 1,267 ticks
after the start of the step. A single column at −884 reports emptiness.

This extends the [ten-word family](../../hidden_tile/holly_sixteen_tag/README.md)
by six words. There are sixteen possible register contents, with seven
slots at most. This remains finite storage. The construction does not
encode seven independent bits or an unbounded queue.

## Four recurrent writes

The last step of each row below removes a one and appends `011`. The
cycle continues on the same orbit for every subsequent group of three
steps. The other two steps remove a bit and append nothing.

| Initial word | After one step | After two | After three | Older bits ahead of the new triple |
| --- | --- | --- | --- | --- |
| 011 | 11 | 1 | 011 | ε |
| 1011 | 011 | 11 | 1011 | 1 |
| 011011 | 11011 | 1011 | 011011 | 011 |
| 1011011 | 011011 | 11011 | 1011011 | 1011 |

For a write at zero-based step n with r surviving bits, the three
new digits occupy slots r through r+2 on step n+1. Site −619 then
reads them in order on steps n+1+r through n+3+r. For r=4 a subsequent
write occurs before even the first of these digits reaches the head.
[Screen.feedback and Screen.recurrent](../../../Rule30/TagRelayApexTagFeedback.lean)
prove the slot and head observations on the same physical trajectory.

Starting with `01011` instead gives `01011 → 1011 → 011 → 11 → 1 → ε`.
Here the third step sees a zero and suppresses the complete appendant.

## Shared physical program

The [Apex](../overview/README.md) launch and receiver use distance
1,347. At tick 16,992 the 38-site message begins at +165. The two
[cut](../../../Rule30/TagRelayApexTagCut.lean) visits start the landing with
19-bit keys 287969 and 523775. The [print](../../../Rule30/TagRelayApexTagPrint.lean)
visit uses 141005 and 75556. Both continue with 234614, 5467, thirteen
spins and eight common extra spins. The only branch information
entering the landing is the generated packet. At tick 17,380 the
result is back at the origin with the required western continuation.

The [dictionary](../../../Rule30/TagRelayApexTag.lean) is indexed as follows.

```text
label    0        1   2    3    4       5   6     7
word     0011011  01  111  011  011011  ε   1011  0111
label    8        9   10       11    12    13  14     15
word     1        11  1011011  1111  0011  0   01011  11011
```

At the second cut the possible labels are 2,3,4,5,6,8,9,15.
At print they are 3,5,6,8,9,15. The source correspondence uses
precisely these domains. It imposes no interpretation on a print
applied to an unreachable label. [Tag.physical](../../../Rule30/TagRelayApexTagRun.lean)
proves the source agreement on every step, with one encoding admitting
fixed periodic exteriors. Existence of the western period follows
from the repeated command program. Its exact value is unknown.

## Reading every site

Each pair gives a tick offset and an absolute site. All occupancy
samples are active high. Data slot 2 is active low. Decoded data
outside the tape is zero. The observations apply at all visits
regardless of the cursor or future western commands.

| Slot | Data | Occupied |
| --- | --- | --- |
| 0 | (1267, −619) | (696, −643) |
| 1 | (934, −640) | (1096, −694) |
| 2 | inverted (711, −603) | (892, −640) |
| 3 | (761, −631) | (1078, −559) |
| 4 | (910, −645) | (763, −627) |
| 5 | (894, −639) | (894, −639) |
| 6 | (1302, −753) | (1302, −753) |

[Screen](../../../Rule30/TagRelayApexTagScreen.lean) checks reliable prefixes
through 416 and 605 ticks of pulse evolution with the eastern cells
unconstrained. [Read](../../../Rule30/TagRelayApexTagRead.lean) uses these
checks and ordinary light cones to recover all fourteen observations.

## Empty visits

At step n, site −884 is high at tick 17,380n + 2,115 iff the queue
is empty. Between these samples the column is identical on all inputs.
The [Beacon](../beacon/README.md) test needs no step counter.
Its 16 samples within a 3,286-tick interval match exactly at start
times 17,380n + 2,109 for empty steps. The full consecutive word works
as well. The empty queue remains empty.

| Initial words | First empty step | First Beacon start |
| --- | --- | --- |
| ε | 0 | 2,109 |
| 0, 1 | 1 | 19,489 |
| 01, 11 | 2 | 36,869 |
| 01011, 11011 | 5 | 89,009 |
| All other dictionary words | Never | None |

## Replay

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_tag 1011011 --steps 10
python3 -m research tag_relay_apex_tag 01011 --steps 6
python3 -m unittest discover -s tests -p test_tag_relay_apex_tag.py -v
lake build Rule30.TagRelayApexTagFeedback
```

The replay preloads a finite prefix of the chosen length from the
step count alone and attaches the initial packet. It schedules all
measurements before simulating any step. The decoded tape, empty sensor,
38-bit message and final packet are compared with an independent cyclic
tag calculation after sampling. The infinite-orbit statement uses the
Lean encoding.
