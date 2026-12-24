# A comparison that writes one bit and preserves a whole register

A register of any width w ≥ 2 holds an arbitrary binary word. Place
two fixed packets to its east on a blank row. Each packet's location
encodes one nonnegative count. The register can be loaded before
either count is chosen. After the initial row, all cells follow Rule 30.

When a moving signal first goes high, wait one tick. The comparison,
the control and the updated target are now **three neighboring raw
cells**. Every other bit of the register is back at its initial value.

```text
initial word                            output
...  u  v  b  x                         ...  u  v  b′ x
                                      b′ = b XOR ((A ≤ B) AND x)
```

One tick later another gate physically uses b′. For widths at least
four the u cell becomes u XOR (v OR b′). Nothing tells the gate the
values of the counts, the result or when to act.

## Reproduce the row

All coordinates increase from west to east. Ray j means site t+j
at time t. Write the w register bits at sites 10−w through 9 in
the order shown. Thus the control x is at 9 and the target b at 8.
Set site 10 high. With D = 12 × 2^w put the following two words
at their starting coordinates. All other sites are zero.

| Count | Start | Word, western bit first |
|---|---|---|
| A | 4 + D (2A+1) | `00001101111001101000010111010110` |
| B | 4 + D (2B+2) | `00000110111100111110001000100001` |

These are independent placements. Even when A = B their starts are
at least 48 apart. There are exactly 31 high cells outside the word,
regardless of the counts. The distances between them can grow without
bound. The two patterns have been [checked in Lean](../../../Rule30/CouplerStripeBankShape.lean).
The [layout theorem](../../../Rule30/CouplerStripeBankLayout.lean)
identifies the entire initial row, including both blank exteriors.

## Read the first signal

Inspect just ray 11, starting at time zero. Its first high is at T−1.
The reader can ignore these formulas.

```text
P = 6 × 2^w
T = P × (1 + min(2A, 2B+1))
s = [A ≤ B]
```

| Time | Ray 8 | Ray 9 | Ray 10 | Ray 11 |
|---|---|---|---|---|
| 0, P, 2P, …, T−P | b | x | 1 | 0 |
| T−1 | NOT b | NOT x | NOT s | 1 |
| T | b XOR (s AND x) | x | s | s |

Every register cell has its original value at each earlier visit.
Between visits the word evolves. Omitting both packets leaves a single
high next to the word. Then the same visits restore the register
forever and ray 11 never goes high.

## Why one write is special

The [two-port receiver](../stripe_dock/README.md) gives a constant
pair of input bits (1,0) until the first message. The two independent
addresses use even and odd indices, so the first wins precisely when
A ≤ B. The proof applies a fixed 15-step local calculation to the
auxiliary carrier, obtaining the two constant words above. The actual
encoder places those words directly.

In the frame moving east, each bit XORs with the OR of its two eastern
neighbors. A single fixed high on the east gives a triangular action on
the word. Each additional western bit can at most double the period.
Thus P suffices for every word. At T−1 the change to (NOT s,1)
preserves the OR of the two ports. Ray 9 still flips. Ray 8 sees a
different OR exactly when s AND x is high. Deeper cells use the same
two neighbors as on the idle evolution. At T, therefore, the whole
register agrees with the input except for that one controlled write.

The entire eastern region from the start of the word onwards returns
after a finite power-of-two period. The result and its physical use by
the next gate recur on the same trajectory. This bound is large and
does not give an efficient simulation. The proof concerns the first
signal from a restored state. It does not assign the same meaning to
every later high.

[Two rails](../../../Rule30/CouplerStripeBankFeed.lean) ·
[First pulse](../../../Rule30/CouplerStripeBankPacket.lean) ·
[Return period](../../../Rule30/CouplerStripeBankHolding.lean) ·
[Count order](../../../Rule30/CouplerStripeBankOrder.lean) ·
[Write equation](../../../Rule30/CouplerStripeBankWrite.lean) ·
[Other bits](../../../Rule30/CouplerStripeBankRegister.lean) ·
[Full return](../../../Rule30/CouplerStripeBankEcho.lean) ·
[Separated addresses](../../../Rule30/CouplerStripeBankMarks.lean) ·
[Local patches](../../../Rule30/CouplerStripeBankPair.lean) ·
[Raw outputs](../../../Rule30/CouplerStripeBankResult.lean) ·
[Next gate and recurrence](../../../Rule30/CouplerStripeBankReuse.lean)

## Check it

```sh
make orbit_fast
python3 -m research.coupler.stripe_bank.coupler_stripe_bank 10011001 3 5
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank
lake build Rule30.CouplerStripeBankReuse
```

The [native replay](coupler_stripe_bank.py) saw the signal at tick
10,751, site 10,762. At 10,752 the word was `10011011`. Reversing
the counts to 5 and 3 gave the original word at 12,288.
The [tests](../../../tests/python/coupler/test_coupler_stripe_bank.py)
include every word of widths two through five for each of the three
orders and an independent scalar check of the preparation.

The stride is exponential in register width. Each cycle restores the
same comparison program and initial data. The next challenge is to
retain a changed word through another decision and to have earlier
results control the subsequent memory operation. This gate does not
give a universal halt signal.

[Successive literal writes](PIN.md) now use the new target to start
the next operation across a blank interval. The proof covers every
prefix of a finite list with its unread suffix fully restored.

The [growing clock](LINK.md) accepts the last instruction's output on
the same row. Two live registers can then jointly control a later
write. The initial preparation uses the expected arrival time.

For a fixed rank this [timing requirement is exact](WINDOW.md).
With just two literal inputs, one clock bit also decides whether the
other stays visible forever at the western register.

[A single tick](DEGREE.md) can also use all n lower bits together,
at any chosen width. Each prepared row visits every assignment on
a fixed recurring schedule. The control has odd truth-table parity.

[Common growing addresses](CLOCK.md) work for all finite words on
one clock. Even beyond the last loaded bit, different inputs
repeatedly select different memory operations at the same site.
