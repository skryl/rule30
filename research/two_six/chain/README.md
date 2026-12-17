# One physical decision controls the entire instruction

On every finite two-counter program, a single Rule 30 cell selects the
next label, the destination's halt bit and the full updated register
word. The row contains the two possible sets of output ports. It takes
one physical test and then eight ticks per output bit. Both registers
are unrestricted. The [eight-tick parallel circuit](../cell/README.md)
is faster, but has a separate test for each bit.

With the launch at 11, **site 12 at tick one** is the decision. Changing
only that cell selects the other complete record. On an ordinary run
there are no writes or resets during the instruction. To run another
instruction, an external procedure reads the emitted digits and prepares
a fresh row. A single autonomous simulation remains open.

## A guarded selector

Take a pair of data bits Y and N. In a frame moving right one site per
tick, a block has sixteen sites numbered 0 through 15. Its packed word,
low bit on the left, starts at 31505. XOR with 290 for Y and 27784 for N.
The masks are disjoint, and at the opening Y and N themselves are visible
at offsets 1 and 3. Let B be site 16 and require site 17 high.

| Offset in the moving frame | After eight ticks |
| ---: | --- |
| 0 | B |
| 1 | 1 |
| 4 | Y if B is high, N otherwise |

[Block.run](../../../Rule30/TwoSixChain.lean) verifies the eight possible
continuations through offset 20. More distant material cannot affect
these outputs. In particular, after the eight ticks, B and its guard
are ready at the input of the next block to the left.

The [loader](../../../Rule30/TwoSixChainRun.lean) uses the triangular inverse
from the [arbitrary-width borrow circuit](../../double_tape/cascade/README.md).
When preparing the lower blocks, each target bit determines one initial
bit by XOR after all sites above it have been fixed. Their cones end
strictly below the incoming B. Thus the same preparation works for
either decision. The packed seed is generally a mixture of many port
bits. The simple masks occur at each block's opening time.

## Launch and readout

An [initial NOR](../../../Rule30/TwoSixChainStart.lean) supplies B. For a test
of X the inputs are the low bit of the least digit and zero. For Y
they are the two bits of the least digit modulo 3. In the
[base-six encoding](../overview/README.md), B therefore means the register
is positive. For increments the circuit launches high, for halt low.

Each destination digit is the combination of a bit and a trit.
Depending on the operation, the layout represents 2T + B′ or 3B′ + T
using one bit B′ and a two-bit trit T. The [wiring](../../../Rule30/TwoSixChainDigit.lean)
takes each candidate bit from just one old digit, with no knowledge
of which port the physical test will select. The output announces
its own layout, shared by the success and fallback paths.

For M labels and n input digits the circuit has
L = 2 + M + 3(n + 1) output slots, using at most 16L + 4 sites between
blank tails. Slot i is sampled at tick 9 + 8i and site 8 − 8i.

| Slot | Meaning |
| --- | --- |
| 0 | Bit and trit layout |
| 1 | Destination halt bit, at physical site 0 on tick 17 |
| 2 through M + 1 | Next program label, one-hot |
| M + 2 onward | n + 1 digit triples in increasing place order |

[Chain.instruction](../../../Rule30/TwoSixChainRead.lean) proves exact agreement
with the next finite register record. Chain.change proves the same
output law under either forced choice. If a positive branch is forced
on zero, the circuitry takes a floor quotient, which can cease to
represent a valid pair. [Chain.redirect](../../../Rule30/TwoSixChainSwitch.lean)
also allows a later edit. Replacing the one bit at tick 1 + 8k,
site 12 − 8k redirects every output from slot k onward, leaving
earlier observations alone.

## Limits and replay

A [four-site receiver](../alert/README.md) with a different header
now gives a clean deadline on tick 13 and relays its decision into
this same serial selector. A later false hit is also proved.

The destination bit is only meaningful at its sample time. In the
two-label program DECY(1,0), HALT with both counters empty, site 0
reads `011010110101011000` from ticks 0 through 17. Its early high
bits would be false alarms. The current observer also follows the
moving output and performs a fresh triangular load between instructions.

```sh
python3 -m research two_six_chain 2 1
python3 -m research two_six_chain 2 1 --flip
python3 -m unittest discover -s tests -p test_two_six_chain.py
lake build Rule30.TwoSixChainSwitch
```

The example takes 340 input sites and emits 21 bits, ending on tick
169. The X decrement selects label 1 with magnitude 6. The single
edit selects label 2 with unchanged magnitude 12. The [replay](two_six_chain.py)
uses a byte inverse and then runs the actual binary recurrence.
[Tests](../../../tests/python/two_six/test_two_six_chain.py) include scalar space-time evolution,
all eight continuations, and edits on an 88-bit chain. The [cross-check](../../../tests/crosscheck.py)
compares the Lean port words and expected outputs with the Python loader
and its physical outputs on seven complete records.
