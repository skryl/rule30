# A remote gate chooses where changed data will be reported

Read sites −17 through 5 at every ordinary tick. Look for this one
word, in order of increasing site.

    10111111011101010111001

For any two-input truth table and any distance parameter n, two raw
cells in an initial Rule 30 row supply the operands. A finite word of
any length may follow the transmitter. After initialization the whole
row runs freely.

* On false, the word never occurs at the detector.
* On true, it occurs indefinitely. A listener joining at tick t sees
  a hit before max(t, 4263+70n)+1208.
* Every hit identifies a real decision using a changed operand.
  Putting any changed operand site back to its previous value on a
  separate copy suppresses the ensuing low gate and advances the next
  instruction by eight ticks.

The same fixed rule applies to every program, distance and suffix.
The detector has no time argument, memory or feedback into the row.
There is no common deadline for all distances. A single layout makes
one permanent choice of station. This does not simulate the halting
problem or issue a sequence of freely programmable remote requests.

## What a hit certifies

Let r be a hit. The last five cells of the pattern are 11001 at
sites 1 through 5. Sites 1 and 2 hold a register bit and its copy.
The three following cells form the tested operand. At least one of
these three has changed since r−8. This holds even if the register
was disabled at r−8.

| Tick | Actual sites or effect |
| --- | --- |
| r−8 | The two register copies agree. Reversing only the first here would change the coming branch. |
| r | Both copies are one. Sites 3 through 5 read 001. |
| r+1 | The instruction takes NAND of two ones. |
| r+4 | The answer zero has reached site 2. |
| r+7 | Sites 0 through 2 read 000. |
| r+8 | Both register copies are now zero. Site 4 has also been written. |
| r+9 | The usual short-branch instruction is absent. |
| r+17 | The next instruction starts. Reversing only the new site 4 at r+8 changes its four data cells as a group. |

Restoring a changed operand site at r gives the short branch, with
the next instruction at r+9. The comparison rows are used only to
establish causality. All the reports refer to the original unedited row.

A second detector reads sites −17 through 12. It uses the same first
18 clock cells and the [twelve-cell overwrite test](../lamp_renew/README.md).
It too stays silent on false. On true it reports before
max(t, 4263+70n)+1216, from any listener start t. Each report
announces a transfer of one in which the source at site 4 changes to
zero eight ticks later. Restoring the old one then reverses the command
at the next tick without altering either register copy.

## Layout and routing

Use [Jump's transmitter](../../quick/jump/README.md) through tick
D = 4242+70n. In receiver coordinates the operands are at 934+15n
and 936+15n. The truth table g has bit a+2b equal to the desired
result on input a,b. Its physical pulse has the polarity specified
by Jump. If a pulse means true, subtract 13 from every receiver
coordinate. Otherwise subtract 6. This puts the true station at
physical zero. The translation depends only on the chosen program.

At D the first 25 positive cells contain one of two incoming words.
Read all packed words with the low bit at the left. The same 21
boundary requests are used in both cases. Their site-zero bits form
0x13a7b0, and the site-one bits requested on low ticks form 0x2b0df.
The requests are encoded backwards into the initial left half.

| Incoming | First 25 cells | Protected cells at D+21 | Selected origin in receiver coordinates |
| --- | --- | --- | --- |
| No pulse | 0x21d443 | 0x3ea in 10 cells | 6 |
| Pulse | 0x1a52ae3 | 0x11577 in 19 cells | 13 |

A known high bit at the last protected site makes the next value
independent of the unknown eastern neighbour. Otherwise discard the
last site from the guarantee. This certifies the table for every
suffix. The two frames agree on all nonpositive receiver sites at
handoff. From there the chosen eight-tick processor runs forever.
Its clock and all data are physical cells. The rightmost one of a
terminated suffix moves one site right per tick. At time t, the half
line from site 9+t onward still distinguishes the entire input.

A hit would force high, low, low at site zero of the receiver in
three consecutive ticks. The seven-tick incoming clock excludes this
except possibly across the join. The next two ticks exclude the join.
In the following 21 rows the first six positive cells never match the
frame. After handoff the wall itself excludes the unused station.

## Dependence on distance

For each distance the left period is common to all programs and
inputs. Each inverse step carries two bits of state. Among five
successive occurrences of the old spatial period boundary two have
the same state. Repeating the intervening segment constructs the
new period. The right tail is always zero.

This receiver cannot share an eventual western tail across two
different distances, even after translation. Eleven ticks before
handoff, the remote western pattern has five ones per seven sites.
By that date the shorter layout has already reached its final clock,
whose far western phases never have that weight. Equal initial
tails would still agree sufficiently far west at this common date.
The executable replay for n=0 finds period 56 after 26,523 sites
in receiver coordinates.

## Replay and proof

Run from the repository root.

    python3 -m research.general.lamp_relay.lamp_relay --all --tail
    python3 -m research.general.lamp_relay.lamp_relay --block 11 --gate 6 --inputs 1 0 --rounds 340
    python3 -m unittest tests.python.general.test_lamp_relay

The replay watches every tick, checks complete eastern storage after
handoff, and starts separate single-site comparisons from the actual
orbit. Its suffix option supplies the packed natural number directly.
Use one for the empty terminated suffix. The Lean input list supplies
the two operands followed by the suffix, with the terminator added
by the encoding.

Import [LampRelayResult](../../../Rule30/LampRelayResult.lean) and
use namespace `Rule30.Quick.LampRelay`.

| Theorem | Claim |
| --- | --- |
| `literalInput`, `remote`, `shared` | Raw operands, locations and common periods at fixed distance |
| `active`, `quiet` | Whole selected row and startup exclusion |
| `detects`, `reportsLiteral`, `provenance` | Existence, exact dates and physical decisions |
| `listening`, `reports`, `sound` | Fresh-start bounds and exact overwrite detector |
| `extent`, `stores` | Storage growth and injectivity at all ordinary ticks |
| `horizon` | Arbitrarily long indistinguishable observations followed by opposite outcomes |
| `distinctInput`, `differentPeriods` | Obstruction to a common left tail across distances |
