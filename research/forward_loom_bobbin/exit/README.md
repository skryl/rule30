# Branch after counting on the original Bobbin

Pick a positive number of four-sweep rounds and two arbitrary destination
tapes. **One common suffix makes a two-bit counter select the next
program after its final reading.** The only input choice is the first
bit of `01` or `11`. It changes two raw cells in the initial frame.
All five appendants stay `10000,00100,01000,0,00110`.

Take the destinations to be `10000` and the empty tape. The first
survives forever and the second genuinely exhausts. For one round,
both runs use the following command schedule.

| Initial bits | First reading | Second | Third | Fourth | Phases entering the decoder | Outcome |
|---|---|---|---|---|---|---|
| 01 | 01 | 10 | 11 | 00 | 11343 | Survives |
| 11 | 11 | 00 | 01 | 10 | 22120 | Exhausts |

For more rounds repeat the four readings. Only the final reading uses
the changed phase. All preceding readings have the ordinary counter
phases. Each run starts from a finite binary word and uses no edits.

## Proof

Import [Exit](../../../Rule30/ForwardLoomBobbinExit.lean) in namespace
`Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit`. The parameter n
counts extra rounds, so the number of generated readings is 4(n+1).

1. Start with the [counter](../counter/README.md) frame
   `cell 0 true (a,true)` and replace its usual trailer with a suffix
   of inverse keys. Each key emits the next suffix and sets the next
   write position. The usual positions for the four generated frames
   are 4, 2, 0, 0. Change the last zero of the last round to one.
   [Run](../../../Rule30/ForwardLoomBobbinExitRun.lean) proves the whole raw
   queue and exact command dates, which are independent of a.
2. [Watch](../../../Rule30/ForwardLoomBobbinExitWatch.lean) proves that the
   generated values increment by one modulo four. At the last
   reading the current pair is `a0`. The high register is read 8,377
   commands into the frame, at phase three. A high appends one zero.
   A low appends nothing. The next data sweep starts at four and
   leaves the decoder at one for a low or two for a high.
   [Marker](../../../Rule30/ForwardLoomBobbinExitMarker.lean) proves this
   first cursor follows the high bit even if that bit alone is
   replaced in the generated frame. This diagnostic covers the
   first cursor. The later branch proof uses the ordinary frames.
3. Five sweeps deliver [the two paths](../../../Rule30/ForwardLoomBobbinExitRead.lean).
   The data precede the program in the FIFO. Each of
   [ten packets](../../../Rule30/ForwardLoomBobbinExitPath.lean) leaves both
   cursor histories unchanged and emits one selected residue on one
   history, nothing on the other. Concatenating packets installs
   the corresponding suffix after the remaining data.
4. [Suffix.fixed](../../../Rule30/ForwardLoomBobbinSuffixErase.lean) supplies
   a suffix for each remainder that clears it and reaches any chosen
   FIFO. `continuations` combines both suffixes into a single decoder
   valid for every round count. `exit` proves the equivalence for
   eventual raw exhaustion and `haltOrCount` lets the surviving
   branch start an arbitrary permanent array of counters.

This is a scheduled, single exit. The suffix is spent. Each additional
round requires a larger installation. There is no indefinite supply
of instructions, classification of the five-rule system or Rule 30
alarm here.

## Compressed replay

The direct construction can be very large. For the one-round example
above, both tapes have 30,599,195,803,498,860,358,876,653,125,318,362,346,134
cells. The common final high-bit command is
57,045,917,512,445,508,616,582,503,704,293,200,903,113, counting from zero.

[The replay](forward_loom_bobbin_exit.py) executes the data frame
with the raw appendants. It independently checks all twenty path
and packet combinations, then finds cleanup schedules of 110 and
121 sweeps for the two data remnants. It counts the encoded suffix
without expanding it. Each inverse key writes digit r using threes
to advance to r−1 and a two to emit r. Every internal gap therefore
depends on a pair of adjacent digits. Counts of those pairs and
the two endpoints suffice for each enclosing key. The tests compare
these calculations with literal keys and packet banks.

```sh
python3 -m research forward_loom_bobbin_exit 1
python3 -m research forward_loom_bobbin_exit 3 '' 10000
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_exit.py'
lake build Rule30.ForwardLoomBobbinExit
```
