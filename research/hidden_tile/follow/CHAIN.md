# Rereading computed writes forever

The [AND-addressed lookup](COMPUTED.md) finishes at tick 91. What
happens to its output if Rule 30 keeps running? On the same ordinary
trajectory it becomes the address of a two-entry write. That output
becomes another address. **An infinite sequence of these reads and
writes exists on every input**, with the original finite patch and
the same two periodic backgrounds.

There is an important limit on this statement. A trace observer finds
the times and identifies the gates. The Rule 30 trajectory receives
no instructions, edits, copies or timing pulses from the observer.
The theorem does not put this scheduling computation inside Rule 30.
Even the idle field contains these gates. A finite program directing
an unbounded computation and a physical alarm triggered by its halt
are still open.

## One read and write

Use coordinates moving one cell east per tick. Ray j at tick t is
ordinary site j + t. In this frame a cell updates by XOR with the OR
of its next two eastern neighbors.

The [write law](../../../Rule30/HiddenFollowWrite.lean) uses gates with
a delay d from 3 to 9 ticks. The entries are distinct raw cells among
the next 17 cells east of the address. Each can have a fixed inversion
for that gate. For one occurrence, read the following values at time t.

| Value | Moving ray |
| --- | --- |
| Old target O | j − 1 |
| Address A | j |
| First entry B | j + 1 + u, XOR the sign s |
| Second entry C | j + 1 + v, XOR the sign t′ |

At time t + d the target holds **O XOR (if A then C else B)**.
With the surrounding guard bits fixed, this equation holds for all
16 independent assignments of the four input cells. Flipping one
raw operand at read time changes the output exactly when that entry
is selected. In the observed occurrence B and C have opposite values,
so switching the address switches whether the target changes.

## Why this can continue without a supply of input records

The [recurrence theorem](../../../Rule30/HiddenFollowRecurrence.lean)
assumes only that highs occur arbitrarily late and arbitrarily far
east. The [periodic eastern tail](../../../Rule30/HiddenFollowStore.lean)
provides this condition on every lookup input.

1. Prescribe any ray and either address value. Label the ray by a
   short word starting at it. For this argument alone, encode the
   desired address as zero. Complementing the low bit commutes with
   the update of this window.
2. Extend each word on the east by all four pairs. Apply one Rule 30
   tick and truncate to the original width. These edges cover every
   trajectory.
3. A [certificate](../../../Rule30/HiddenFollowCertificate.lean)
   assigns each word a gate with its full equation, or a rank. On
   a gate-avoiding trajectory the ranks cannot increase. A tie forces
   membership in a specified set of survivors. The rank eventually
   stabilizes, after which all words are survivors.
4. Extend each survivor by two more cells and repeat. The
   [kernel-checked tables](../../../Rule30/HiddenFollowTables.lean)
   cover 3,584 cases, including 353 truth tables.

| Width | Cases | Survivors |
| ---: | ---: | ---: |
| 6 | 64 | 49 |
| 8 | 196 | 152 |
| 10 | 608 | 211 |
| 12 | 844 | 277 |
| 14 | 1,108 | 154 |
| 16 | 616 | 37 |
| 18 | 148 | 11 |

Each last survivor is below 256. The ray eight cells east would
therefore remain zero forever. A permanent zero forces both eastern
neighbors to stay zero by the update equation. Iteration contradicts
the hypothesis on the east. Hence gates with either prescribed
address occur arbitrarily late on every ray.

## Does the next gate really use the previous output?

Yes. At a write time S take the ray j receiving the result. Wait for
a later gate on j at which the address equals its value at S. The
cell may change during this gap. The [chain theorem](../../../Rule30/HiddenFollowChain.lean)
makes the equality uniform over **both** settings of the result and
every possible western half-line. The same waiting time, gate, and
signed operands work in either case. To find a suitable time one can
track the parity of the intervening ORs to the east, without reading
the address or the target. A zero parity restores either value.

In a separate diagnostic copy, flip just that result at S. This
reverses the address at the same read time and switches which entry
is selected. The old target may also have changed during the gap,
so the rigorous guarantee concerns **whether the target toggles**.
The theorem applies at each link individually. It does not say that
one flip reverses the entire infinite trace.

The [continuation proof](../../../Rule30/HiddenFollowContinue.lean)
starts the chain with the tick-91 result. Each following address
moves one ray west. The original fixed detector reports only the
initial lookup. In a second application the [indexed tape](../index/README.md)
has a [hierarchy of gates](../../../Rule30/HiddenFollowBank.lean) on
an active input. At every digit i one fixed gate recurs every
68 × 2ⁱ ticks, with identical signed entries and alternating
addresses and write enables. The existing seven-site detector
signals activation of this hierarchy. Neither detector certifies
a halt after an arbitrary number of writes.

## Replay

From the repository root run

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_chain 1101
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_chain.py'
```

The four input bits are X, Y, B, C. For 1101 the initial lookup yields
one. The following first four events are direct measurements using
`orbit_fast` with the AVX-512 backend.

| Ray | Stored | Read | Done | Address | B C | Old | New |
| ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: |
| 1768 | 91 | 94 | 97 | 1 | 0 1 | 0 | 1 |
| 1767 | 97 | 99 | 104 | 1 | 0 1 | 1 | 0 |
| 1766 | 104 | 106 | 109 | 0 | 0 1 | 0 | 0 |
| 1765 | 109 | 111 | 117 | 0 | 1 0 | 0 | 1 |

The tests measure 100 consecutive writes on each of the 16 active
inputs and run separate single-cell interventions. The unbounded
claim comes from Lean. The [generator](hidden_tile_follow_certificate.py)
recreates the finite tables deterministically.

On the relay family a [fixed cycle](LOOP.md) now supplies eleven
immediate handoffs with a physical identifier at each address.
