# One site drives a complete pulse and a fixed alarm

A 137-site packet reads the **single bit** at its eastern edge.
Everything farther east can be arbitrary. The packet has two
switches k and f. The resulting bit is

~~~text
(b AND k) XOR f.
~~~

These are all four unary Boolean maps. At a contact site j the
keep switch k occupies sites j−2 and j−1. The flip switch f
occupies nine sites at offsets −16, −15, −14, −12, −11, −9, −7,
−5 and −4. Every other packet bit is fixed. Changing either
switch leaves the entire western half-row beyond the packet
unchanged for a fixed continuation.

## A universal single-bit receiver

At tick 69 the packet emits the standard early or late
[carry pulse](../buffer/README.md) at j−68. The result already
occupies site j−63. At tick 78 the same result is the input
to a fresh command at j−59. The low pair presented to the west
is common to **all four commands, both inputs and every eastern
suffix** until that next contact.

[Turn.Pulse and Ready](../../../Rule30/HiddenTileTurnPacket.lean) prove
the transfer. The proof starts from 138 known bits. At each step
either the last two known bits are lost or the next unknown bit
cannot affect the answer and only one bit is lost. The
[finite check](../../../Rule30/HiddenTileTurnCheck.lean) obtains at least
22 known bits on the early branch and 40 on the late branch.
[Turn.contact](../../../Rule30/HiddenTileTurnRun.lean) checks the nine
common pairs before the pulse exposes its value. One can change
the contact bit alone in a diagnostic run, leaving the rest of
the command stream in place.

[Turn.watch](../../../Rule30/HiddenTileTurnDock.lean) also accepts a
delayed input. Choose a duration d and n with
11(d + 69) + 40 ≤ 10n. The candidate is at physical site
10n + 59 at tick d. It may have an arbitrary continuation
to its east at that tick. Supply a common prelude on the ray
that starts at 10n + 59 − d and moves right one site per tick.
Only the first bit and the OR of the first two bits of the ray
need to be known before tick d, by
[Turn.observe](../../../Rule30/HiddenTileTurnTrit.lean). The installer
uses that prelude and its length to prepare the western region.
Matching the prelude must be proved for the actual unedited orbit.
The detector fires exactly at tick d + 68n + 80 when the
candidate bit is one, and never otherwise.
If the candidate itself is known to be zero, Turn.observeSecond
uses one extra tick and an adjusted western region to test the
next bit instead. This covers either kind of first disagreement
between effective trit histories.

## Finite command programs

For m commands the encoder has a finite patch of 23138 + 24623m
sites with fixed exterior periods 2 and 26. The initial bit
occupies j = 859 + 919m. It is the only physical difference
between the two initial rows for a fixed program. At tick 78i,
site j − 59i contains the bit after i commands. The fixed
193-site detector at −194 fires precisely at tick 5520 + 5926m
if the final bit is one. The proof covers every tick from zero
to infinity.

[Turn.automatic and parity](../../../Rule30/HiddenTileTurnLogic.lean)
compile a two-state automaton one symbol at a time. The compiler
uses local transition tables and inverse strips. It never computes
the live state. The switch positions above refer to the packet
when reached. Later packets are installed through inverse Rule 30
steps. Their initial representations can extend farther west.
[Turn.pivotal](../../../Rule30/HiddenTileTurnLogic.lean) proves that flipping
an intermediate bit changes the eventual verdict exactly when
all subsequent commands preserve dependence on their inputs.

~~~sh
python3 -m research hidden_tile_turn NN0N 1 --toggle 3
python3 -m research hidden_tile_turn NN0N 1 --toggle 1
python3 -m unittest discover -s tests -p test_hidden_tile_turn.py
~~~

The normal replay uses a single unedited orbit. The optional
second orbit tests one change at a chosen boundary. This is a
one-bit command stream. It still needs a source of newly generated
commands to simulate a queue of unbounded size.
