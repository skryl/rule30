# Four independent counts select a write to a separate register

The smallest of four nonnegative integers selects a reversible
operation on **three independent literal bits**. The bits are in
a different part of the initial row from the four counts. A
second write uses the result one tick later. For example, one
choice writes a controlled NOT and then adds the AND of the
original inputs into the third bit by XOR.

Once the initial row is set, only Rule 30 acts. To see when the
word arrives, follow twelve adjacent cells moving east by one
site per tick. The first of four literal words carries the
two-bit opcode. The next two results need only fixed delays of
eleven and twelve ticks from that event.

## Setup

Use the same 980-cell [periodic background](README.md) on both
sides. For any width W ≥ 3 place a binary word on sites
307, 306, 305, …, 308−W, in that order. Denote the first three
bits by r, s, z. For each lane i = 0, 1, 2, 3 independently,
let its input be nᵢ and write its constant 249-cell packet from
the [arrival table](ARRIVAL.md), starting at site

```text
140 + 980 × 2^W × (4 nᵢ + i + 1).
```

Positions are the only count-dependent part. The four packets
are disjoint. Their contents are independent of the memory.
The tie order is increasing lane number.

Write R(t,j) for physical site j+t at tick t. Scan R(t,308)
through R(t,319) in increasing order at every tick. Let h be
the **first** match against any word in the table and put
T = h+11. Each word begins with its lane number in binary.

| Lane | Packet index | Command word | R(T,306) | R(T,305) | R(T+1,305) |
|---:|---:|---|---|---|---|
| 0 | 0 | `000011011110` | ¬s | z ⊕ s | z ⊕ NAND(r,s) |
| 1 | 3 | `011001001000` | s ⊕ r | z ⊕ r ⊕ s | z ⊕ AND(r,s) |
| 2 | 5 | `101111011001` | s ⊕ ¬r | z ⊕ r | z ⊕ NOR(r,s) |
| 3 | 6 | `111001100010` | s | z ⊕ ¬r | z ⊕ (r OR ¬s) |

In every row R(T,307) = r. Thus each lane gives a permutation
of all eight triples at T. At the next tick the actual local
update is

```text
R(T+1,305) = R(T,305) XOR (R(T,306) OR R(T,307)).
```

The final column follows from that physical use of the new s
and the retained r. No restoration of both control bits at
T+1 is assumed.

## Checkpoints, preservation and replay

Define k = minᵢ(4 nᵢ + i) and P = 490 × 2^W. The first match is
at h = P(k+1)−11 and identifies lane k mod 4. The receiver
does not need either k or P.

* At ticks 0, P, …, kP the whole W-bit word is restored on its
  original moving sites.
* At T every loaded site j ≤ 139 is also restored. The other
  sites between this region and the three active bits can
  change. For two words with the same packets, the easternmost
  differing memory bit always remains different at its original
  moving address. This proves injectivity on the entire word at
  every tick, without a reader for the changing part.
* The actual word and the entire region to its east eventually
  return together. For B = 2^W × (4 Σᵢ nᵢ + 5), one sufficient
  period is 490 × 2^(980B + W − 308). From each such reset,
  the same first marker and both writes recur on the same orbit.

The spacing cost is exponential in width. The replay bound is much
larger. The recurrence restores the input and program. It is open
how to retain a changed word across a reset, choose a fresh
operation from its new contents and continue indefinitely.

## Proof

The two characteristic directions give complementary facts.
In the east-moving frame a cell is XORed with a function of its
two eastern neighbors. If an eastern tail returns after Q ticks,
one more cell to its west returns after 2Q. On the undisturbed
exterior 490 ticks suffice. This gives both the waiting period
and the longer reset bound.

In the west-moving frame R(t,j) has address j+2t. Through the
leading packet the other senders cannot influence the result.
The [settled 14-tick packet histories](TRIPLE.md) give every
control bit entering the active register in the last 84 ticks.
At the start of that interval all three bits still follow the
idle row. In the proof, invert 84 idle updates and then apply
the incoming updates. Lean checks the control bits against the
actual orbits and all 32 input and opcode combinations by kernel
reduction. The actual evolution always proceeds forward.

The twelve-cell test is absent everywhere on the idle exterior.
During the crossing, all 80 candidate windows from T−90 through
T−11 have been checked for each lane. Only the last is a match.

The main results under `Rule30.WriteChain.Switch.Register` are
[Cycle.extend](../../../Rule30/CouplerStripeSwitchRegisterRight.lean),
[Comes.trigger](../../../Rule30/CouplerStripeSwitchRegisterTrigger.lean),
[retained and Race.skipped](../../../Rule30/CouplerStripeSwitchRegisterHold.lean),
[Race.result and Race.repeats](../../../Rule30/CouplerStripeSwitchRegisterResult.lean)
and [content and Race.andGate](../../../Rule30/CouplerStripeSwitchRegisterCircuit.lean).

## Forward replay

```sh
make orbit_fast
python3 -m research.coupler.stripe_switch.coupler_stripe_switch_register 1 0 0 0 --word 110
python3 -m unittest tests.python.coupler.test_coupler_stripe_switch_register
lake build Rule30.CouplerStripeSwitchRegisterCircuit
```

For this example the first word is `011001001000` at tick
7829. At tick 7840 the memory reads 100. At tick 7841 the third
bit becomes 1. The [forward replay](coupler_stripe_switch_register.py)
takes raw Rule 30 samples every tick. For a quick check use three
bits and small counts. A longer word or larger counts increase
the size of its simulated light cone.
