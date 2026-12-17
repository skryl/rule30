# A growing register with a reusable direction write

`Rule30.DoubleLiveLiftRun` proves another simulation of the ordinary
[two-counter transfer program](../live_ladder/README.md). It uses the
same finite encoding and stationary alarm. The new moving stage
stores a persistent unary register on fixed ray addresses. Both
growth instructions append one physical bead each. Flipping the
direction written at empty X selects the opposite legal transfer
at exactly the original launch tick.

For each odd input the theorem `Rule30.Two.Lift.unbounded` gives one
infinite sequence of legal rounds on one unmodified orbit. At boost
number a the physical prefix is 1^(i+j+2a) followed by a zero.
Both registers reach the entire new total and both empty on each
round. At every empty-X turn a separate counterfactual experiment
is possible, with a single-site edit and no timing adjustment.

This example decides parity. It leaves general two-counter instruction
routing and universality open. The observer retains an active ray
address, varies the sampling interval and searches for a suitable
new direction ray when a round starts. The upper register records
the total during a transfer. The individual split is decoded using
the direction and the wait to the next toggle. A local mechanism
for choosing the new ray remains open.

## The persistent word

Use the same right-moving frame as in the ladder proof. One base
strobe lasts 310 physical ticks. Ray j complements after 2^j base
strobes and has period 2^(j+1). All higher rays return after this
half-period. Higher rays have smaller indices.

At mass n the physical word on rays 0 through n+1 is

```text
1 ... 1   0   b
n beads   end mode
```

A high mode bit means the next instruction is boost for odd n,
grow for even n. A low bit selects the transfer stage. The
unary register has the following independently proved operations.

| Theorem | Effect |
| --- | --- |
| `Stored.zero` | Ray 0 is low exactly at zero |
| `Stored.increment` | Append a bead, set the next delimiter and choose the new mode |
| `Stored.decrement` | Remove the last bead of a positive register and choose the new mode |
| `Stored.fixed` | Preserve all these cells at every multiple of 2^(n+2) base strobes |
| `Stored.more`, `Stored.less` | Iterate either operation to arbitrary finite depth where defined |

To increment, wait 2^n strobes. The delimiter becomes a one.
If ray n+1 is high, wait another 2^(n+1) to clear it. If ray
n+2 disagrees with the desired mode, wait 2^(n+2) to set it.
The exact delay is one of 1, 3, 5 or 7 times 2^n. Each correction
preserves the bits already written. Decrementing n+1 to n takes
one or three times 2^n. The register operations use two probes
and one probe respectively once the delimiter address is known.
The extra decrement primitive is available independently. The
simulated transfer loop consumes the growing register through its
two increment instructions and keeps it frozen across each leg.

## Transfer and physical intervention

At transfer mass n, one slow strobe lasts 2^(n+2) base strobes.
The active ray J = n+2+h complements after 2^h slow strobes.
A sufficiently deep ray supplies a high run with 2n holds, then
a fall. `gate` proves existence. `far_gate` allows the same run
one full period later, within four half-periods of the chosen ray.
The register stays fixed while waiting.

On a nonterminal instruction the next visit is one slow strobe
later. The direction bit XOR its next sample gives the zero flag
at every decrement test. At empty X the bit falls. After 2^h−2n
slow strobes the same bit starts the return with exactly 2n holds.
At empty Y it rises, and one more half-period of the mode ray
switches the controller to boost. Each increment changes the
upper register by one. The next outward leg uses a deeper ray.

`Window.fork` edits the false bit just written at the first slow
strobe after the empty-X test. At the original return launch, the
original and edited rows differ on the active ray and agree on
every higher site. All addresses through J are unchanged. The
ordinary readout is (back0, 0, n) and the edited readout is
(drain, n, 0). Both satisfy the same simulation relation.
`Window.pair` proves the two transfers decode correctly at every
visit through the next zero flag. The edited run leaves the
stationary detector quiet forever.

For the stationary guarantee the edit must occur after quiet clock
startup and to the right of site 11. `lower` proves the ray bound
r_J ≥ d − 4·2^J − 6, where d is the start of the left periodic
tail measured in moving coordinates at installation. A full extra
direction period moves the physical site right by 620·2^J cells.
This supplies enough separation on every round by choosing J deep
enough. `Node.follow` gives that choice within the ordinary route.
`Round.walk` counts 4n+4 instructions between successive boosts,
where n is the new total. `Walk.law` checks them against source
execution. `simulation`, `valid` and `correct` link the machine to
the continuously monitored stationary alarm.

## Replay

```sh
lake build Rule30.DoubleLiveLiftRun
python3 -m unittest tests.python.double.test_double_live_lift
python3 -m research double_live_lift 1 0 --rounds 3 --fork
```

The executable uses exact periodic moving columns. A fork computes
the actual suffix at the write tick, flips one bit and evolves that
suffix independently. The tests also compare both sides of the first
fork with single-tick packed Rule 30 updates through the next zero.
The level cap defaults to 25 to control exponential memory use.
Failure to find a gate within this cap raises an error.

The first three rounds of the example give these physical ticks.

| New total | Active ray | Empty X | Common launch | Next zero test |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 10 | 1077565 | 1335485 | 1395005 |
| 5 | 18 | 227752045 | 308619885 | 309016685 |
| 7 | 21 | 2259477165 | 2907372205 | 2909594285 |
