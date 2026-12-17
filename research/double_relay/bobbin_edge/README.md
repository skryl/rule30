# A finite reader for an expanding queue

The [eight-phase program](../bobbin_eight/README.md) with multiplicities
(3,2,1) makes an aperiodic sequence of choices on every positive seed.
Each choice conditionally writes two P records. Their later presence or
absence selects another write after all the older records pass.

A finite reader now recognizes **every choice and every return** on
the stream of head samples. It keeps eighteen bits and one three-valued
register. The inputs are single bits in order. No seed, command count,
instruction phase, queue length or schedule of decisions is supplied.

For seed 1 the first seven reports occur at commands 33, 73, 137, 241,
401, 641 and 1001. They carry 11, 00, 11, 11, 00, 00 and 00. In each pair
the first bit comes from the decision and the second from the return.
These are source commands. The [moving Queue](../../compass_queue/overview/README.md) still
uses an external observer to authenticate each command opening and obtain
one raw Rule 30 bit. The finite reader starts at that interface.

## Two recognizable events

Measure gaps as differences between the positions of consecutive highs.
For example, adjacent highs have gap 1. The heads in one round of
positive count n = 2m+r are exactly

    P^n   W^n   (UV)^m U^r

with P = 10000000, W = 0100, U = 0010 and V = 0001.
[Pattern](../../../Rule30/DoubleRelayBobbinEdgePattern.lean) proves these
positions for any authenticated raw sample stream. The
[gap classification](../../../Rule30/DoubleRelayBobbinEdgeGap.lean) gives the
following tests.

| Location of consecutive highs | Gap |
| --- | ---: |
| Within the P pass | 8 |
| Last P through first W | 9 |
| Within the W pass | 4 |
| Last W through first U | 5 |
| Within the U,V pass | 3 or 5 |
| Last V or U through the first P of the next round | 1 or 2 |

A short gap ends at the start of the next P pass. The bit two places
back is the generated decision. A nine-command gap ends at the high of
the first W. At that point the return is one place back for a zero
decision and seventeen places back for a one. This extra distance is
exactly the two eight-bit records whose conditional write is being tested.

[Edge](../../../Rule30/DoubleRelayBobbinEdge.lean) and
[Find](../../../Rule30/DoubleRelayBobbinEdgeFind.lean) first establish the simpler
aligned description. Every eighth sample starting at command zero
shows n highs then n lows in each round. Its rises and falls suffice
to recover both [output positions](../../../Rule30/DoubleRelayBobbinEdgeOutput.lean).
[Stream](../../../Rule30/DoubleRelayBobbinEdgeStream.lean) proves the short and
long gap tests detect exactly those edges without using the alignment.

## Executable rule

Number slots in the [window](../../../Rule30/DoubleRelayBobbinEdgeWindow.lean)
from 0, the newest, through 17. Start with zeros and an empty register.
On each bit, shift it into slot 0, then run the following two tests.

1. If slot 0 is high and either slot 1 or slot 2 is high, save slot 2.
2. If slots 9 through 0 read 1000000001 and the register holds a bit b,
   report b together with slot 1 for b = 0 or slot 17 for b = 1.
   Clear the register.

The tests never overlap. A long gap with an empty register stays silent.
[Memory](../../../Rule30/DoubleRelayBobbinEdgeMemory.lean) gives the finite state
and update function. In [Reader](../../../Rule30/DoubleRelayBobbinEdgeReader.lean),
`exactReader` proves both directions of the report condition. For round k
let T be the start of round k+1 and N its record count. The sole report
for k occurs at T+8N+1. Both bits are the parity of the count in round k.
The proof of `report` also identifies the actual subsequent queue after
each conditional write. This finite processing of authenticated samples
leaves the physical opening search and moving tap addresses external.

## Replay

```sh
python3 -m research double_relay_bobbin_edge
python3 -m research double_relay_bobbin_edge 25 --commands 7000
python3 -m unittest tests.python.double_relay.test_double_relay_bobbin_edge
```

The Python source driver supplies just the head of each literal binary
queue. Timestamps are attached outside the reader. The tests check all
eighteen-bit windows with a pending one, the two sample locations, silent
controls and exact report dates. Lean covers all positive seeds and all
rounds, including the connection to the moving Rule 30 samples.
