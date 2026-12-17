# Forward-only launch tracking

The [Guard compiler](../overview/README.md) now has a temporal cursor protocol
that finds genuine launches on the ordinary Rule 30 trajectory. All
temporal positions move forward or stay put. The protocol reads the
table from the moving header. It needs no start age, calibrated taps,
stored copy of the surviving tape or rewinding echo interval.

[Forward.detects](../../../Rule30/CopperGuardForward.lean) proves that the
protocol reports iff the source reads a marked one. If i is the first
marked step, `exactVisit` places the report **on the actual row after
4i+4 pops**, the first genuine launch with a high
[blank-strip meter](../meter/README.md).

**The cursors remain external.** They can separate by unbounded amounts,
compare rows at different times and scan arbitrarily far left within
each row. Calling the protocol forward-only describes time, with no
restriction on travel inside a row. The proof does not supply physical
cursors, a bounded local observer or an autonomous halt signal.

## Read a packet

At each strobe compare rows in the moving frame. Start just west
of the source on each row and scan west together. The row with the
longer gap before its first one wins. Equal gaps tie. This is
[Echo's scan](../../../Rule30/CompassQueueEchoGap.lean).

Keep a reference at a packet launch. A scout moves forward one strobe
at a time. Save the **302nd** row that beats the reference, then
continue to the **814th**. Compare the two winning rows.

| Result | Read | New reference |
| --- | --- | --- |
| First gap longer | 1 | 302nd winner |
| Second gap longer | 0 | 814th winner |
| Tie | Empty | Old reference |

Here is why it works. In units of `J = 2^j` for the current packet
address j, the two candidate delays are 603 and 1627. Raw gap order
agrees with order of the number of trailing zero bits of stream age.

| Packet | Extra zero bits at 603 J | Extra zero bits at 1627 J |
| --- | ---: | ---: |
| 0011 | 12 | 10 |
| 0010 | 10 | 12 |
| Empty | 2 | 2 |

For a one the scout is 1024 J past the new reference, a quarter of
its next winning delay of 4096 J. No contact has been missed.
[Scout](../../../Rule30/CopperGuardScout.lean), [Read](../../../Rule30/CopperGuardRead.lean)
and [Drain](../../../Rule30/CopperGuardDrain.lean) verify the comparisons,
survivor row and bounded overrun.

## Restore the phase without rewinding

A zero or an empty appendant needs no further motion. A nonempty
appendant v needs an advance of `B K`, where B is the header-derived
`body(v)` and K is the period at the **end** of the surviving tape.
The protocol never computes K.

1. Park a data cursor at the survivor. Continue the packet reader
   with a temporary reference, ignoring any writes, until it sees
   empty. This inner pass never reports a halt.
2. Keep that empty row as reference. The scout is now 1627 end
   periods past it. Each subsequent row that ties or beats this
   reference is exactly one more period from the previous one.
3. For the next `B / 3` such periods, move the data cursor three
   strobes for every one scout strobe. During one final period move
   the data cursor `B mod 3` strobes per scout strobe.
4. The data cursor is now at the next real launch. Have all other
   cursors join it by moving forward.

In absolute stream ages, the empty row is K, the scout finishes at
`(1629 + floor(B/3)) K`, and the data cursor at `survivor + B K`.
Every nonempty Guard output has B at least 2468, sufficient to keep
the scout behind. The algorithm can use four temporal positions for
the data, temporary reference, scout and saved candidate.
[Beat](../../../Rule30/CopperGuardBeat.lean), [Pace](../../../Rule30/CopperGuardPace.lean)
and [Chase](../../../Rule30/CopperGuardChase.lean) prove the displacement and
ordering. The protocol relations verify these operations directly.
They do not encode a particular mobile-head machine model.

## Report and replay

The moving header supplies the fourth rule of each four-rule slot.
A displacement of 2486 identifies the special output `1110`.
[Dispatch](../../../Rule30/CopperGuardDispatch.lean), [Header](../../../Rule30/CopperGuardHeader.lean),
[Route](../../../Rule30/CopperGuardRoute.lean) and
[Arrival](../../../Rule30/CopperGuardArrival.lean) verify the program selection,
uniqueness, source equivalence and exact destination.

```sh
lake build Rule30.CopperGuardForward
python3 -m unittest discover -s tests -p 'test_copper_guard*.py'
c++ -O3 -std=c++17 native/copper_guard_forward.cpp -o /tmp/guard-forward
/tmp/guard-forward
```

The [four-cursor replay](../../../native/copper_guard_forward.cpp) uses separate exact
128-bit projections of a compact `11` seed with period 32. The compact
panel lacks the program header, so this test supplies displacement
2486 for the marked branch. The scout stops after 6,664,795 elapsed
strobes on the inner pass. After the chase it is at 10,060,379.
The data cursor lands on the marked row at **10,183,259 strobes**,
or 325,864,288 ticks, matching the independent meter test. On
`0010` the first survivor is at strobe 1627 and the next read finds
empty. Separate arithmetic tests cover longer queues and repeated
writes without evolving their full physical cones.
