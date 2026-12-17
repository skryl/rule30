# A generated comparison bit drives two more gates

A stationary 193-bit detector reports exactly

~~~text
E = [population(w) ≥ k]
R = B XOR E
V = D XOR (C OR R)
~~~

B, C and D are raw control bits. The result E is produced by the
travel of a signal across the population word. The two operations
using E and then R happen on consecutive ticks of the same ordinary
Rule 30 orbit. There is no intervention in the construction.

[Register.correct](../../../Rule30/HiddenTileRegisterCode.lean) requires
k ≤ population(w) + 1. At threshold one it covers **every** finite
word, including the empty word. Taking C and D zero gives XOR of B
with the OR of that word. Taking B one complements the comparison.
C one masks both the generated bit and the written bit. At threshold
two, for words containing at least one 1, the comparison distinguishes
one occurrence from at least two. Nothing is claimed for larger
shortfalls.

## Physical sites and times

Let n be the word length. The write tick is

~~~text
J = 116 · 34(n + 1) + 7140n + 1326k − 24
~~~

[Register.Prepared.first and written](../../../Rule30/HiddenTileRegisterWrite.lean)
give the following ordinary cells. An empty entry is unused.

| Tick | −3 | −2 | −1 | 0 |
| --- | --- | --- | --- | --- |
| J − 1 | C XOR B | B | 0 | E |
| J | D | C | R | |
| J + 1 | | V | | |

At J + 1 the 192 sites from −194 through −3 always present a
fixed word. It contains copies of `0010101101010` at offsets 0
and 32, with all other bits zero. The detector appends a 1 at
site −2. It checks these same sites **at every tick**. It reports
once at J + 1 when V is true and remains silent forever otherwise.

[Register.Upper.feed](../../../Rule30/HiddenTileRegisterContact.lean) proves
the incoming pair agrees with an idle period-17 clock until the
last comparison step, when the pair at −1,0 is 0,E. The lower
predecessor construction uses only the idle clock and the three
control bits. The [recovery calculation](../../../Rule30/HiddenTileRegisterWrite.lean)
protects everything west of −1 through J. The actual bit at −1
is the live result R.

[Early exclusion](../../../Rule30/HiddenTileRegisterApproach.lean) uses the
absence of the second short word in the unprocessed tiles and
then a checked calculation over the last 162 ticks through J for
all eight possible controls. For [late exclusion](../../../Rule30/HiddenTileRegisterAfter.lean)
a short overlap check covers the next eight ticks. An alternating
western region then covers site −194 forever.

## Independence and interventions

[Register.code k](../../../Rule30/HiddenTileRegisterCode.lean) reads B,C,D
followed by w. The finite patch is the half-open interval

~~~text
[−202 − 4J, 751 + 1684n)
~~~

Its surrounding periods are 2 and 26. At fixed length and threshold,
[Register.separate](../../../Rule30/HiddenTileRegisterPacket.lean) proves
that the region west of −J depends only on the controls and the
remaining region depends only on w. The controls are installed by
a backward calculation with O(J²) bit work. Each population symbol
is a literal 8280-bit packet. Changing one such symbol replaces
only that packet. The installer does not evaluate the population,
either gate, or the shortfall assumption.

[Register.only](../../../Rule30/HiddenTileRegisterDiagnostic.lean) compares
two ordinary runs with opposite B and identical other inputs.
At tick J the **entire reached rows differ at exactly one site**,
the written cell −1. The same file also proves two separate causal
tests. Replacing just site 0 at J − 1 by a chosen e gives the verdict
D XOR (C OR (B XOR e)) two ticks later. Replacing just site −1 at J
by r gives D XOR (C OR r) one tick later. Either flip changes the
detector exactly when C is zero.

## Replay

~~~sh
python3 -m research hidden_tile_register 001 --threshold 2 --controls 100
python3 -m research hidden_tile_register 101 --threshold 2 --controls 100
python3 -m unittest discover -s tests -p test_hidden_tile_register.py
~~~

The first command reports at 39825. The second is silent. Each
replay checks all ticks through the output and 18 additional ticks,
then runs both individual flips from the original initial row.
The Lean theorem handles the infinite future.

This is one comparison followed by two local updates. Repeated
use of the resulting bit in an unbounded tag computation remains open.
