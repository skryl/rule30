# The generated head changes a later memory cell

Use the [Relay](../../compass_queue/flare_relay/README.md) program `1,1,01`,
starting at slot zero with a one in slot one marked. Both input
families below have m+1 actual `01` writes before step t = 3(m+1).
Use the same [Valve](../valve/README.md) encoding on both,
with the western closure 33 ticks earlier. The origin, width, tails
and all cells from site 9 on are unchanged.

Read only **000010011 at sites 6 through 14**, at every tick.

| Input | First marked step | Memory write | First alarm |
| --- | --- | --- | --- |
| `101 (101)^m 0` | t+1 | 209t−121 | 179+209t |
| `001 (101)^m 1` | None | No write at that test | Never |

The write occurs 300 ticks before the positive alarm, after an
unbounded number of rejected contacts. The negative execution
continues to write and never empties.

## What distinguishes these contacts

Put K = 19t−11 and T = 11K = 209t−121. On every earlier contact
at tick 11j, 0 ≤ j < K, sites 163 through 165 read `001`. On the
positive run they change at T−1 and T as shown below. Both runs
have **the same high value at site 165 on every contact**, including T.

| Sites 163..165 | Tick T−1 | Tick T |
| --- | --- | --- |
| Positive | 001 | 011 |
| Negative | 000 | 001 |

At each of these writes the two inputs on the left are zero. Thus
ordinary Rule 30 copies the previous sample at site 165 into site
164. A high at 165 on the test tick itself cannot explain the result.

This uses another mode of the [two-cell register](../register/README.md).
The two decisive prefixes starting at 152 are `0x3478` and `0x2478`,
packed with the lower site first. Every cell above 165 may be
arbitrary. The two words differ only at the memory cell 164.
For the high memory, the first nine bits become 376 eleven ticks
later and the first four become zero after another eleven. With
memory low, the corresponding values are 120 and 8. The western
front has 311 ticks remaining. The high branch reports after 300,
and the low branch cannot beat closure. A tie is also excluded.

The proof never assumes a read schedule to obtain the detector
signal. It follows the wave emitted farther east through the plate,
including thirty refined arrival phases, to force the actual bits
at the read and write. The contact numbers above describe the
resulting orbit.

## Two separate one-cell diagnostics

On the ordinary positive run, the Queue promotes its generated head
at t+12 at site 48+104t. Run the following diagnostics separately
from the same initial state.

* Flip the promoted head at that tick and position. This prevents
  the high sample at T−1 and leaves the memory low at T. The input
  cell 165 still reads high at T. There is no eventual alarm.
* Leave promotion intact. At T, flip only the newly written site
  164 back to zero. Again the detector remains silent forever.

For m = 0 the promotion, write and report occur at ticks 15, 506
and 806. The western closure is at 817. There are 46 earlier high
contacts. Neither diagnostic is part of the ordinary evolution.

## Proof and limits

[Memory](../../../Rule30/ForwardLoomMemory.lean) proves both possible responses
with free higher continuation. [Mask](../../../Rule30/ForwardLoomMemoryMask.lean)
and [Wave](../../../Rule30/ForwardLoomMemoryWave.lean) check the refined wave.
[Relay](../../../Rule30/ForwardLoomMemoryRelay.lean) and
[Route](../../../Rule30/ForwardLoomMemoryRoute.lean) prove the earlier contacts,
actual writes and memory diagnostic.
[Patch](../../../Rule30/ForwardLoomMemoryPatch.lean) gives the finite encoding,
halt equivalence and first report. [Cascade](../../../Rule30/ForwardLoomMemoryCascade.lean)
proves that changing the single promoted head prevents the later
physical write.

The unbounded source family still has a known length-dependent
decision window and specific endpoint wiring. The broad passive
reader can recover the prefix as in Relay. It supplies no gating,
timing or other input to the nine-cell detector. Arbitrary cyclic
tag halting and Rule 30 universality remain open.

~~~sh
lake build Rule30.ForwardLoomMemoryCascade
make orbit_fast
python3 -m research forward_loom_memory --count 0
python3 -m unittest discover -s tests -p test_forward_loom_memory.py
~~~

The [replay](forward_loom_memory.py) follows both ordinary runs and
the two separate diagnostic cones for a finite horizon. The all-time
statements use the Lean proofs.
