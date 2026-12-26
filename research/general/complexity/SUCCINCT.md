# Compact starting words on a fixed Rule 30 controller

A finite description can stand for a very long patch. After installation
the patch evolves by ordinary Rule 30. The decoder reads no later row
and sends no further instructions. The distinction matters even when a
small experiment can sample every gate in the time interval of interest.

## What is stored

[Words](../../../Rule30/SuccinctWord.lean) are binary literals, pairs
printed left to right, or a given number of copies of another word.
Both a zero count and an empty block are legal. Widths can be computed
without printing anything. To read one cell, descend into one child of
a pair or reduce the index modulo the repeated block's width. The proof
of `exact_lookup` compares this procedure with the entire expanded list.

The [binary encoding](../../../Rule30/SuccinctCode.lean) uses these tags.

| Tag | Rest of the code |
| --- | --- |
| 00 | Literal length followed by exactly that many bits |
| 01 | Two word codes |
| 10 | Copy count followed by one word code |

For a number, use its binary length k (one for zero), k ones, a zero,
then its k bits in low-to-high order. The parser rejects surplus and
noncanonical data. Lean proves both round trip and unique spelling of
each syntax tree. Wrapping a word in a repeat of count 2^n adds
exactly 2n+5 bits. This code is a tree. It supplies no shared references
to distinct occurrences of the same subprogram.

A [loader](../../../Rule30/SuccinctSeed.lean) fixes the two periodic
backgrounds. Only the start position and finite word may depend on
the input. Each resulting orbit agrees pointwise at every tick with
the usual explicit encoding. This transfers an eventual detector
property in both directions. As with ordinary encoding, a universality
argument still needs an effective compiler and a physical halt event.
A size claim must account for the compiler and the particular spelling
of the input.

## What the controller can access

[One eventually periodic western strip](../../../Rule30/SuccinctStrip.lean)
can serve every eastern word. For a fixed WestEight cycle, the period,
starting phase and finite western header are independent of all data.
[After t turns](../../../Rule30/SuccinctWest.lean) the eastern word
has grown by 9t cells. Appending a one before launch distinguishes
trailing zeroes and costs eight code bits. At every turn the whole
eastern register still distinguishes every pair of different marked
inputs. This is injectivity. It does not give a local instruction for
reading a chosen distant bit.

On the fixed cycle 3,4,6 put a 21-cell little-endian header
58640 + 5a + 576b + 32c before any eastern word. At tick 16 the cells
at −2, 2 and 4 are a, b and c. At tick 24 site −3 contains b when c
is high and the complement of a otherwise. [The same selector law](../../../Rule30/SuccinctWestMux.lean)
holds at every visit k, with command tick 24k+16 and base site −3k−2.
The operands are then the current physical cells at offsets 0, 4 and 6.
The header costs 36 code bits including the join.

For the first r visits it suffices to load 21r eastern cells. Every
input window lies in the corresponding light cone. The final output's
ordinary cone includes site 21r too, but the selector law eliminates
this one extra cell. The theorem `West.Mux.replay` gives exact equality
of all those observations with the full orbit. It says nothing about
later visits or the rest of the full register.

[Rigid eight-tick waves](RIGID.md) have only 205 possible phases.
On a command phase, keeping 14 eastern sites protects the moving
contact indefinitely. Keeping 17 protects the entire gate window.
Both bounds are sharp for these whole-row backgrounds.

## Reproduce

~~~sh
make orbit_fast
python -m research.general.complexity.succinct --rounds 1024 --exponent 120 --backend avx512
python -m research.general.complexity.succinct --rounds 1024 --exponent 120 --backend avx2
python -m unittest tests.python.general.test_complexity_succinct
lake build Rule30.SuccinctWestMux
~~~

Both native replays used 21,504 eastern cells and found 904 high
outputs. The input describes 21 + 7·2^120 cells in 297 bits. The
fixed western controller is common to every run. The numerical replay
tests a bounded prefix. The proof of the gate and prefix laws holds for
all finite words and all visit counts.

The [address-table classifications](ADDRESSED.md) use other input
languages and a different physical machine. No P or PSPACE hardness
claim for these repeated words, or new lower bound for ordinary
explicit prediction, follows from the replay.
