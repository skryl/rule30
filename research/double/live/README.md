# Two unary inputs with a stationary comparison

The [Live encoder](../../../Rule30/DoubleLiveEncoding.lean) loads two natural
numbers into one Rule 30 row. The last beads of equal inputs meet at
tick `64*X + 59`. When X is smaller, a different fixed word occurs at
that tick. When Y is smaller neither word ever occurs. The same two
detectors run continuously for every pair, including zero inputs.

```sh
python3 -m research double_live 2 2 --word 0x1234567
python3 -m research double_live 2 5
python3 -m research double_live 5 2
python3 -m unittest discover -s tests -p 'test_double_live.py' -v
lake build Rule30.DoubleLiveEncoding
```

Each number supplies its own string of ones, including one extra bead.
For example, X = 2 and Y = 5 supply `111` and `111111`. Each string
continues with zeros. The encoder takes those two strings and an
arbitrary right word. It never evaluates a comparison of the two
current register values. The physical comparison gates work for
**arbitrary** bead trains, including trains that become occupied
again after an empty command.

## What happens in one command

Write B and C for the current occupancy bits. Times in this table
are measured from the start of each 64-tick command.

| Tick | Site | Value |
| ---: | ---: | --- |
| 57 | 0 | NOT B |
| 59 | 0 | NOT C |
| 59 | 2 | NOT B |
| 61 | 1 | B AND C |
| 61 | 2 | B equals C |
| 63 | 2 | Neither B nor C |

[The gate proof](../../../Rule30/DoubleLiveGate.lean) works with no hypothesis
on the positive half-line. At tick 59 the two low readings at sites
0 and 2 together enable the test. At tick 57 site 2 is always high.
Every other tick has a high site 0.

At the enabled tick, the following B and C beads will reach site zero
62 and 64 ticks later. [The detector proof](../../../Rule30/DoubleLiveDetector.lean)
shows that site −62 is high exactly when the next B bead is absent.
If it is absent, site −64 is high exactly when the next C bead is
also absent. The resulting tests are

| Sites −64, −62, 0, 2 | Meaning at an enabled tick |
| --- | --- |
| `1100` | Both trains end their current run |
| `0100` | Only the first train ends its current run |

All 63 intervening cells are determined under these conditions. The
67-cell words on sites −64 through 2 consist of the first bit in the
table, then 31 copies of `01`, then `1000`. The theorem `Fits.event`
proves both directions at every tick. For the unary inputs,
`coincidence` and `before` give the exact times above. At command entry,
[the earlier instruction taps](../../../Rule30/TwoLiveTap.lean) give the two
unary zero tests two ticks apart at site −121.

## The input representation

Let A(t) be high except at tick 57 of a command with B present and at
tick 59 with C present. Write W(i,t) for the value at site −i. At each
possible low tick, site 1 is zero. The long initial high interval gives
this property for tick 57, and a two-tick calculation gives it for 59.
The [left-column recurrence](../../../Rule30/DoubleLiveCore.lean) is therefore

```
W(0,t)   = A(t)
W(1,t)   = A(t+1) XOR A(t)
W(i+2,t) = W(i+1,t+1) XOR (W(i+1,t) OR W(i,t)).
```

The initial row uses W(i,0) at every nonpositive site. No boundary
is driven during the run. After any n commands, the whole left
half-line is exactly the encoding of the two trains with their first
n beads removed. This is `Fits.after`. It holds for the same orbit
that produces the physical gate outputs.

If both trains are empty from command k onward, [the tail
bound](../../../Rule30/DoubleLiveTail.lean) gives alternating background
from site −(256k + 2) westward. Sites starting at 1 contain the
right word, least significant bit first, with zeros beyond it.
The two fixed tails are `10` and `0`, indexed outwards. The right
word may contain the [thirty-ray controller](../counter/README.md).
Changing it leaves all left inputs and the comparison table above
unchanged.

The [packed implementation](../../../Rule30/DoubleLivePack.lean) stores time
columns as integers. From adjacent columns u and v it constructs
`(v >> 1) XOR (u OR v)`. A column loses one valid bit at the far end
on each iteration. The proof covers exactly the required range.
[The Python implementation](double_live.py) is checked against complete
Lean patches and uninterrupted Rule 30 runs, including a scalar light
cone test with nonblank right exteriors.

The present return consumes a pair of symbols unconditionally.
On unary trains this realizes clamped countdowns, one step per clock.
An instruction that can restore a consumed bead or change which train
advances using a computed branch remains open.
