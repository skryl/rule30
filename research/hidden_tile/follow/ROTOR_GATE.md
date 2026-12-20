# Conditional activation of the returning register

An [idle three-bit register](ROTOR.md) and its two periodic tails admit a
second construction. The western tail still feeds a stationary alarm.
On the east, two input streams F and G occupy disjoint masks on the same
fixed [pair tape](PAIR.md). Each stream can be prepared without knowing
the other. No pulse time or output is supplied to the initializer.

Watch **17 fixed sites from −1741 through −1725** for the same two
words as the idle register. This works on the untouched Rule 30 orbit.

* If F and G have no common 1, A, B and S keep cycling forever at the
  four contacts of each 34-tick period. No marker ever appears.
* If k is the first shared 1, the high pulse enters the central plate at
  tick 6058 + 3060·k. Every complete register cycle before that time
  follows the ordinary four-contact law. The **first** marker appears
  at tick 31172 + 11940·k, with first bit 0.

The time formulas locate events for verification. The detector itself
just watches for either word. For finite inputs the eastern tape beyond
the operands is the same periodic all-zero-input tape for every program.

## Which raw state is used?

Let T = 6432 + 3060·k, a regular contact at offset 6 modulo 34. Each
entry of the next table lists four consecutive cells in the order A,
internal bit, B, S, moving one physical site right at each tick.

| Time | Ray range | No match | First match k |
|---|---|---|---|
| T | 345–348 | 1000 | 1000 |
| T+1 | 345–348 | 1000 | 1000 |
| T+2 | 345–348 | 1011 | 1000 |
| T+3 | 345–348 | 0101 | 1001 |
| T+4 | 345–348 | 1010 | 1110 |

In particular, the incoming event changes the internal cell at T+3.
It is physically at site T+349. One tick later that same physical site
holds the new A. The internal bit and A at T can be varied independently
in **diagnostic** runs. The detector still first fires at the same date.

| A at T | Internal at T+3 | A at T+4 | First marker bit |
|---|---|---|---|
| 0 | 0 | 0 | 1 |
| 0 | 1 | 1 | 0 |
| 1 | 0 | 1 | 0 |
| 1 | 1 | 0 | 1 |

A at T+4 is their XOR. The third row is the untouched answering run.
The four combinations test causal dependence. The current initializer
does not choose the four cases independently on autonomous runs.
The event detects an input intersection. This does not yet supply a
recurrent unbounded program or a cyclic-tag empty-queue decision.

## Reproduce

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_rotor_gate 101 011 --diagnostic
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_rotor*.py'
```

On AVX-512, 101 and 011 first coincide at k = 2. The contact occurs at
12552 and the alarm at 55052. The replay finds the marker first and uses
its actual date to locate the earlier raw sites for the diagnostic.

[Input](../../../Rule30/HiddenFollowRotorInput.lean) proves the detector
equivalence and repeated pre-event cycles.
[Wait](../../../Rule30/HiddenFollowRotorWait.lean) certifies the moving
clock and the handoff to the gate.
[Gate](../../../Rule30/HiddenFollowRotorGate.lean) proves the two raw
dependencies and the XOR using [open-boundary certificates](../../../Rule30/HiddenFollowRotorGateCheck.lean).
[Read](../../../Rule30/HiddenFollowRotorRead.lean) proves the unchanged
trajectory, the different internal cell in the absent case, and the
stationary report on every branch.
