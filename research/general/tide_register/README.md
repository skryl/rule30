# A repeatedly writable port at site 33

The [Watch receiver](../tide_watch/README.md) on the live one-bit Repeat row
can accept a bit at **site 33 every 22 ticks** while site 6 keeps its
exact oscillator forever. A different pattern at the same port causes
the six consecutive readings **101001** at site 6. The detector needs
no timer. All writes, probes and requests below are **external
interventions**. They test the receiver. An autonomous source still
has to produce the request in the right place.

## Writing and reading a bit

At tick `392 + 22n`, the value at 33 before the write is always 1.
Leave it alone to write 1, or toggle it to write 0. One tick later take
the six bits at 33 through 38 as a little-endian integer `j`. Bit `j`
of `0x5011511110111111` gives the written bit. No two possible
six-bit responses to opposite bits overlap.

The [stream theorem](../../../Rule30/TideRegisterData.lean) holds for **every**
infinite bit sequence. The six-bit readback is an external diagnostic.
It demonstrates local memory for one tick. It does not claim that
arbitrarily many previous bits remain simultaneously readable.

[The invariant](../../../Rule30/TideRegisterFilter.lean) has 2,104 phase
and word pairs on sites 6 through 41, including the original 1,569.
Each transition permits both possible eastern neighbors. The extra
states after a low write all rejoin the original invariant within
17 ticks, ahead of the next slot. The first 27 cells stay fixed by
phase throughout. [Local checks](../../../Rule30/TideRegisterPort.lean)
prove the write and the one-tick readback.

## An identical pulse can also act as a probe

Use three optional flips at site 33 on ticks 392, 414 and 436.
Here a flag of 1 means a flip, so the bit written is 0. With no
probe the oscillator stays unchanged forever for every combination.
Now try an identical flip at the same site on tick 451.

| Earlier flips in time order | First 101001 after adding the probe |
|---|---:|
| 000 | Never |
| 001 | 552 |
| 010 | 618 |
| 011 | 552 |
| 100 | 596 |
| 101 | 640 |
| 110 | 552 |
| 111 | 552 |

[Lean verifies the gate](../../../Rule30/TideRegisterGate.lean) in all 16
cases. The alarm occurs iff the probe was supplied and at least one
earlier pulse occurred. Each reported end tick is also the first
difference from the reference oscillator. In particular a single
pulse at tick 392 and another at 451 are each silent alone, yet
together they cause a report at 596. The proof of this aggregate
memory covers these specific dates.

## A request with an arbitrary number of prior writes

Choose any tick `t = 385 + 22n`, including arbitrarily late dates.
Keep the prior writes. At that tick set sites 33 through 39, in
increasing order, to **0010101**. Stop the interventions and let Rule
30 run freely. The first mark ends at **t + 101**. The upper tail
from site 40 on can have any values at contact.

The [packet certificate](../../../Rule30/TideRegisterPacket.lean) starts with
the 34-bit word `0x2a24e6dc8` at sites 6 through 39, low bit first.
It tracks 252 possible prefixes over 102 dates. At each step it
allows a free eastern neighbor and can discard more high bits.
[The row proof](../../../Rule30/TideRegisterReceive.lean) connects this
calculation to ordinary Rule 30 and the protected western clock.
[The alarm theorem](../../../Rule30/TideRegisterAlarm.lean) shows that even
one flip suffices if the port holds **1010101**. That pattern occurs
on the unmodified live row at tick 803. Flipping only site 33 then
gives the first mark at 904.

A guaranteed periodic opportunity to install seven cells differs from
a guarantee that a one-cell transmission will repeatedly find a ready
pattern. The latter remains open, as does coupling the moving Queue
to this port. The [late-head cutoff](../../../Rule30/TideWatchLimit.lean)
still applies.

## Reproduce

```sh
make orbit_fast
python -m research tide_register
python -m unittest discover -s tests -p test_tide_register.py
lake build Rule30.TideRegisterGate
```

The raw runner samples before each diagnostic flip. Site 6 is never
edited. The tests check the two finite certificates, all probe cases,
the single-site contact and further delayed packets.
