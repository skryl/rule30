# A three-cell vote on an unmodified clock

[Toggle the three cells](https://rule30.computer/#circuits?demo=growth&mode=poll&t=0) ·
[Test a farther request](https://rule30.computer/#circuits?demo=growth&mode=poll&word=000011&t=1894) ·
[Block the request](https://rule30.computer/#circuits?demo=growth&mode=poll&word=100011&t=1894)

Take the period-533 [Canal](../overview/README.md) at phase 11, extending
in both directions. Choose a station at site **d = 533n**. Its three
data cells at **d+24, d+30, d+41** normally read **110** in that order.
Each input bit says whether to flip that cell. Everything else can
stay exactly as it was.

| Flips | Result at the station | Result at the fixed queue at 0 |
| --- | --- | --- |
| 000, with natural background everywhere | Quiet indefinitely | Keeps cycling |
| 100, 010, 001 | The first 11 cells enter a closed set by tick 277 | Keeps cycling indefinitely |
| 110, 101, 011, 111 | First 01 at tick 156 | Drains after 12 + 129n laps |

The clock itself performs a majority vote. Repeating the same bit
three times therefore tolerates any one wrong copy **at this address**.
Only two actual flips are needed to make the queue drain.

## What an observer sees

On a successful vote the first 01 at the source need not have
identical following bits. For mask 011 the next sixteen cells,
packed low bit first starting at d+1, form 0x3a7b. The other three
positive cases give 0x0adb. All four become the **same 0x0adb packet**
at d−41 at tick 285. Each further group of 41 sites costs 129 ticks.

At the fixed [Thirteen queue](../meter_thirteen/README.md)
the first request arrives at **156 + 1677n**. Until then it repeatedly
rewrites 1 → 11 → 1. The real request changes that to 1 → 10 → 0 → ε.
The first **00100 at −11** ends when the queue first empties, twenty
ticks after the request. The first **00 at −26** ends 61 ticks after
the request. Either detector can simply watch one site on every tick.
There is no need to know n or compare multiple signals.

## Many addresses on a single orbit

Use successive periods of the same medium. Set each group of three
toggles independently. Only the **first nonzero group from the west**
matters. A quiet group 000 leaves the medium intact. A single flip at
the first occupied address permanently vetoes every group farther
east. Two or three flips there cause a first alarm regardless of the
rest. This conclusion holds for arbitrarily long input, even if the
farther groups are all high.

The protection has an important boundary. If a single fault strikes
an earlier unused address it can block a later request. The code
does not correct a fault at an arbitrary position in the medium.
For a **nonzero** group the proof allows completely arbitrary cells
east of d+288, including fresh interference there on every tick for
the transport result. The zero group alone is transparent. Its
all-time silence depends on the background remaining undisturbed
farther east.

This is an unbounded priority test with a fixed local alarm, a regular
language. The input sets the masks at initialization. A running
general cyclic tag computation would still have to generate a request
and keep the path open on every nonhalting run.

## Verification and replay

```sh
make orbit_fast
python3 -m research watch_head_canal_poll 000000011100
python3 -m research watch_head_canal_poll 000100011100
python3 -m unittest discover -s tests -p test_watch_head_canal_poll.py -v
lake build Rule30.WatchHeadCanalPollTape
```

The first example accepts at index 2. The entrance receives 01 at
3510, the tape first empties at 3530 and the double low ends at
3571. In the second example a single flip at index 1 vetoes the
later request. Simulation checks a finite prefix. The proof covers
the whole future.

* [Poll](../../../Rule30/WatchHeadCanalPoll.lean) checks the eight masks using
  exact bit arithmetic and proves that only the designated cells change.
* [Route](../../../Rule30/WatchHeadCanalPollRoute.lean) proves transport, closure
  and the evolution of the intact background.
* [Local](../../../Rule30/WatchHeadCanalPollLocal.lean) and
  [Clock](../../../Rule30/WatchHeadCanalPollClock.lean) prove the first contact
  and both alarm dates, including n = 0.
* [Line](../../../Rule30/WatchHeadCanalPollLine.lean) proves priority across any
  sequence of masks. [Tape](../../../Rule30/WatchHeadCanalPollTape.lean) supplies
  a finite binary encoder with two fixed periodic tails. The encoder
  copies toggles directly and pads the final group with zeros.
