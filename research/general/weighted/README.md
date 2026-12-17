# Counting by changing the time an instruction takes

[Run the signed counter](https://rule30.computer/#circuits?demo=weighted) ·
[Try two probes](https://rule30.computer/#circuits?demo=weighted&mode=probes&word=%2B%2B--) ·
[Read one cell](https://rule30.computer/#circuits?demo=weighted&mode=square&word=%2B%2B--)

**A three-state register can carry a signed count in its position.**
Each plus adds one, each minus subtracts one and a dot leaves the count
alone. No fixed limit on input length or count appears in the proof.

For example, `++-` gives $h=1$. After six packets, at tick 1368,
read a 16-bit state starting at cell 20. Changing the last sign to a dot
puts the same state at cell 40 at that tick. Every cell has followed
Rule 30 throughout.

```sh
python3 -m research weighted counter ++-
python3 -m research weighted packets P --state 2
python3 -m research weighted probes ++--
python3 -m research weighted square ++--
```

This is a **blind counter**. Register state affects the count, and
an outside reader can recover it. The instructions do not include
a way to jump to a different program when the count reaches zero.
A separate [clock and guard](../zero/README.md) let the reader consume the count,
report zero to a new register and execute follow-on instructions.

## A packet with a variable running time

A [trit](../packets/README.md) holds 0, 1 or 2. We keep its 16-cell patterns and
326-cell command packets. The table gives the next trit and the time in
ticks for each input. These letter names designate opcodes, distinct
from the two tile names inside the packet recipes.

| Opcode | From 0 | From 1 | From 2 | Operation |
| --- | --- | --- | --- | --- |
| A | 1 in 216 | 0 in 216 | 2 in 216 | Swap 0 and 1 |
| B | 0 in 216 | 2 in 216 | 1 in 216 | Swap 1 and 2 |
| M | 1 in 216 | 2 in 216 | 1 in 216 | Merge 0 and 2 |
| P | 0 in 216 | 2 in 216 | 1 in **228** | B with one possible delay |
| N | 1 in 216 | 0 in **204** | 2 in 216 | A with one possible speedup |

Start in state 1. These pairs restore the state, so their timing effects
accumulate. Each contributes zero extra time if started in 0 or 2.

| Sign | Program | Path | Ticks | Count change |
| --- | --- | --- | ---: | ---: |
| `+` | `BP` | 1 → 2 → 1 | 444 | +1 |
| `-` | `NA` | 1 → 0 → 1 | 420 | −1 |
| `.` | `AA` | 1 → 0 → 1 | 432 | 0 |

## Why the answer is at cell 20h

Start at site $118n$ for $n$ full packets, with the first command closest
on the left. Repeat `00001000111000111111` farther left. The right
tail can be blank. The [step proof](../../../Rule30/Weighted.lean) even permits
arbitrary data to the right. Every twelve ticks the checker verifies that
the last 24 unread cells survive. The light cone protects the rest.

Write $h$ for the number of extra delays minus the number of speedups.
Then $-n\le h\le n$. The packets take $216n+12h$ ticks. The wire advances
one site per tick and the reader consumes $326n$ sites. This puts the
register at $118n+216n+12h-326n=8n+12h$.

Always read at tick $228n$. The remaining time consumes $n-h$ padding
tiles. Each takes 12 ticks, moves eight cells left and preserves the
state. The new position is $8n+12h-8(n-h)=20h$.

Scan sites $-20n$ through $20n+15$ against repeating padding. The first
mismatch lies at offset 8, 14 or 1 in its tile, uniquely identifying
state 0, 1 or 2. The tile's position gives the count.
[Displacement.lean](../../../Rule30/Displacement.lean) proves this decoder correct
for every full-packet program, including the empty one.

## Can we test equality by reading just two cells?

Yes. For $m$ signs, start at cell $228m$. Encode the word once, followed
in execution order by $2m$ padding tiles and two copies with signs
reversed. The compiler needs only to copy symbols and measure length.

| Tick | Trit position | Read this site | Guaranteed 1 if |
| --- | --- | --- | --- |
| $444m$ | $20h$ | $14$ | $h>0$ |
| $1332m$ | $-456m-20h$ | $-456m+14$ | $h<0$ |

In each guaranteed case the probe lands on bit 14 of an unread padding
tile. With equal counts, both samples land on bit 14 of the state-1
register, which is 0. Thus **two zeros mean equal counts**. The other
probe in each unequal case may take either value. [Balance.lean](../../../Rule30/Balance.lean)
proves both directions on one orbit.

## A single fixed cell using multiplication

For a word $v$ let $H(v)$ be its signed count. Let $C(v)$ encode the word
using the sign pairs above. For every sign in another word $u$, issue

```text
selector, C(v), B, C(v with signs exchanged), B, reverse(selector)
```

Use `AA` for plus, `BA` for minus, `AB` for dot. From state 1 these
selectors put the reader in state 1, 2 or 0, respectively. Only state 1
responds to sign pairs with a timing change. The two B instructions
exchange 1 and 2 and then restore them. A plus selects the first copy,
a minus selects the second and a dot selects neither. Reversing the
selector restores state 1. Together the copies contribute
$12H(u)H(v)$ ticks beyond the baseline.

Use the input twice, taking $u=v$. For $m$ signs there are
$L=m(4m+6)$ packets. Start at site $110L+8m^2$. Read **site 14** at tick
$216L+12m^2$. The register now starts at $20H(u)^2$. Its bit 14 is zero
if the counts match. Otherwise the probe falls on a 1 in the padding.
For `++--` and `+++-` we sample the very same site at tick 19,200.
The former gives 0, the latter 1.

[Square.lean](../../../Rule30/Square.lean) verifies the multiplication, fixed
backgrounds, exact register position and equivalence for every input.
The compiler builds repeated copies of the word. Its size and run time
grow quadratically. Both equality tests use scheduled external readings.
Seeing a zero at some other time says nothing about acceptance. A fixed
alarm for an unbounded computation still has to exclude all false hits.

## Can a Rule 30 gate itself use the timing difference?

[Run the clocked NAND](https://rule30.computer/#circuits?demo=weighted&mode=phase&word=NAB&state=1&t=660)
and try the four input combinations below the animation.

Yes, for the parity of the count. Put a four-cell clock `1001` and two
short wire tiles immediately before the leftmost packet. Sample this
header every twelve ticks in a frame moving right one site per tick.
The clock alternates between `1001` and `1101` while the register
consumes the packets. Each baseline command takes 18 clock steps, so
the second bit of the clock at completion gives $h\bmod 2$.

Twenty-four ticks later, a marker at offset 9 goes high for the first
time on this sampling schedule. At that tick, offset 1 holds the parity
and offset 0 holds its NAND with the predicate “the final trit is 2.”
The marker lets an observer wait for completion without computing $h$.

| Program from state 1 | Parity | Final state | First high tick | NAND |
| --- | ---: | ---: | ---: | ---: |
| `AAA` | 0 | 0 | 672 | 1 |
| `AAB` | 0 | 2 | 672 | 1 |
| `NAA` | 1 | 0 | 660 | 1 |
| `NAB` | 1 | 2 | 660 | 0 |

Run `python3 -m research weighted phase NAB`. [PhaseGate.lean](../../../Rule30/PhaseGate.lean)
checks arbitrary finite packet lists, including the timing of the first
high sample. The finite patch works even when both exteriors are
arbitrary. The NAND is a terminal output. How to reuse this NAND as a later command
remains open. The [scheduled zero test](../zero/README.md) uses a different header.
