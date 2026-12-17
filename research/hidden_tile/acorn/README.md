# A stationary receiver remembers the preceding sample

Check **0111 at sites −1 through 2 on every tick**. A low data
sample on its own leaves this receiver silent when it starts
with a high register. Two consecutive low samples trigger a report.
All later rounds run on the same orbit, including after a report.

The [register theorem](../../../Rule30/HiddenTileAcornTrace.lean) uses two
bits on the unedited Rule 30 orbit. Let e(n) be site 1 at tick 22n
and d(n) site 3 at tick 22n+20. Then

~~~text
e(n+1) = (NOT e(n)) OR d(n)
~~~

A report occurs at tick 22n+20 exactly if e(n) = d(n) = 0.
The detector never fires on other ticks. Each report restores
a high register two ticks later. The same is true of every high
data sample. For e(0) = 1, Acorn.Armed.detects gives the all-time
equivalence with an adjacent pair of lows. Acorn.Armed.first locates
the first report on the second low of the earliest such pair.

## Installation

Start with a = 0x27ffee and b = 0x100000. Place the low bit of a
at site −1. Replace the pair by

~~~text
(rotateRight22(a,1) XOR (a OR b), a)
~~~

and repeat one site farther west each time. After 2072 sites the
left exterior repeats every 13123 sites. [Acorn.encoded](../../../Rule30/HiddenTileAcornPeriod.lean)
proves the finite patch representation with a common left exterior
and a blank right exterior for finite input words.

At sites 0 through 9 place any of the [60 entrance words](hidden_tile_acorn.py)
in ENTRIES, lowest bit first. The entire suffix from site 10 is free.
The [invariant](../../../Rule30/HiddenTileAcornTable.lean) has 2745 cases
over all phases and both register values. Closure checks both choices
of the next unknown cell. The [western columns](../../../Rule30/HiddenTileAcornWall.lean)
remain correct on the ordinary orbit. No externally supplied sample,
timing signal or fixed boundary is used during evolution.

## Two independent slots

For arbitrary bits u and v put the following 46-bit word at site 0,
lowest bit first.

~~~text
0x2b283a60458e XOR (u << 14) XOR (v << 24)
~~~

Only sites 14 and 24 change. Site 14 has inverted polarity.
[Acorn.successive and Acorn.coincidence](../../../Rule30/HiddenTileAcornInputs.lean)
prove that e(0) = 1, d(0) = u, e(1) = u and d(1) = v.
Every row is quiet through tick 41. The first possible report at
42 occurs precisely on 00. In a separate comparison, changing
only the generated site 1 at tick 22 on 00 prevents that report.
This veto changes the second data sample too. The edited trajectory
still meets the full entrance condition at 22.

The shorter 24-bit word 0x100c + 2e + 2048d lets sites 1 and 11
set the initial register and first data sample independently. In
both examples the rest of the row above the displayed word is free.

~~~sh
python3 -m research hidden_tile_acorn 00 --rounds 80
python3 -m unittest discover -s tests -p test_hidden_tile_acorn.py
~~~

For the longer layout with a zero continuation, the [ordinary
replay](../../../tests/python/hidden_tile/test_hidden_tile_acorn.py) finds reports at 42 and
1252 on 00. It also finds a report at 1450 on 10. The two specified
inputs determine the first two samples only. Using this coincidence
test for cyclic tag halting would require qualifying the whole
sample sequence on the same orbit.
