# Compact three bits, then use the result

One moving Rule 30 pulse exposes three bits, writes their count in unary
on blank sites and conditionally toggles a fourth bit. A fifth bit is
available at the same instant as the fourth. Its updated value appears
four ticks after the toggle. All these events occur on one ordinary orbit.

The clock fits an unbounded quotient above the five-bit payload. This
gate uses a fixed number of the low digits. A general rule for repeating
the operation on successive generated words remains open.

## Layout

The [divider](HALF.md) first produces its ordinary pulse at a moving port
labelled 0. At tick t the label r stands for the absolute site t + r. The
[extended pulse](../../../Rule30/TrackSpoolQuotientDelayPaceChargeWide.lean)
has a known 27-cell prefix, whose cell 8 is a. The arrival date is
T = 146 + 68m. The 29-cell western section starts with the same raw word
on every input. It waits through a 69,632-tick cycle. The other four
Boolean operands b, c, d and v are represented by additive delays.

```text
m ≡ 166b + 141c + 256d + 512(1+b+d+v)   mod 1024
```

The congruence is a condition on the input code. No phase-dependent
change is made to the board while the program runs. The western
preparation ends at −29 and allows any continuation farther west.

| Tick | Moving sites | Raw values |
|---|---|---|
| T | 8, −13, −12 | a, b, c |
| T | −19, −17, −15 | 0, 0, 0 |
| T + 19 | −19, −17, −15 | a OR b OR c, majority, a AND b AND c |
| T + 19 | −21, −29 | d, v |
| T + 20 | −21 | d XOR (a OR b OR c) |
| T + 24 | −29 | v XOR the branch below |

The three new marks form 000, 100, 110 or 111 as the number of set
heads runs from zero through three. The first mark controls the
immediately following toggle. The rule also sees a neighboring bit
that is one only if the marker is already one.

The final branch is `b XOR d` if c is set and `NOT a OR b` otherwise.
The fifth operand v is literal at T + 19. During the next several ticks
its site contains mixed functions of the data. The current proof does
not expose an unchanged v at T + 20.

## What the causal tests show

The [three-way gate](../../../Rule30/LampStopOctaveRank.lean) allows
forcing a at contact on every one of the 32 input words. Each later
answer then uses the forced value. The clock also carries extra copies
and functions of b and c, so this does not establish independent
one-cell replacement of both of those heads.

The [next operation](../../../Rule30/LampStopOctaveRankNext.lean)
and [its edits](../../../Rule30/LampStopOctaveRankNextEdit.lean)
accept either forced value of d in place of the live one. Forcing
the first unary mark changes this operation only if its neighbor is
clear.

The [five-operand proof](../../../Rule30/LampStopOctaveRankRouted.lean)
and [causal follow-up](../../../Rule30/LampStopOctaveRankRoutedEdit.lean)
give exact conditions for a one-cell flip to change the final answer.

| Intervention | When the answer at T + 24 changes |
|---|---|
| First unary mark at T + 19 | All three heads are zero |
| Newly toggled bit at T + 20 | b and c are zero and either a is zero or d is one |
| Fifth operand at T + 19 | Always |

These changes are separate diagnostic runs. In particular, when
all three heads are zero, changing the first generated mark changes
the next toggle and the answer four ticks later. The ordinary
orbit needs no edits.

## Replay

Build `orbit_fast` and run from the repository root.

```sh
python -m research.general.lamp_stop.octave_rank_replay 1 --whole
python -m research.general.lamp_stop.octave_rank_replay 1 --whole --flip head
python -m research.general.lamp_stop.octave_rank_replay 00000
python -m research.general.lamp_stop.octave_rank_replay 00000 --flip rank
python -m unittest discover -s tests/python/general -p test_lamp_stop_rank.py
```

The first two commands run a complete weighted bank from tick zero.
This short example fixes b, c, d to one and v to zero. Contact occurs
at tick 421406. Flipping just a changes the written count from 111 to
110. The remaining examples start directly from the certified 56-cell
contact window. Only this finite cone is needed for the following 24
ticks. With all inputs zero, flipping the new marker switches the
toggle from zero to one and the final answer from one to zero.

The tests regenerate the [19-cell](octave_rank.py),
[21-cell](octave_rank_next.py) and [29-cell](octave_rank_routed.py)
clock certificates and check all 32 local inputs with four different
single-cell interventions. The scripts produce the finite data verified
by the Lean kernel. The [replay](octave_rank_replay.py) runs the actual
cellular automaton independently of those proof checks.

## Four more operations on neighboring cells

On the branch b = c = 0, two additional western sites and a fourth
independent input w produce a literal gate. The four operands are now
a, d, v and w. At T + 24 moving positions −31 through −28 hold

```text
w   d   f   1       with f = v XOR NOT a
```

The first three cells can take all eight possible combinations.
One Rule 30 tick maps them to `w XOR (d OR f), NOT d, NOT f`.
The next tick uses this new triple immediately. The first cell
then holds the parity of a, d, v and w. The same four-site format
has returned, including the one on the right. Two further ticks
leave the first cell equal to w toggled precisely when v is zero
and a equals d.

[The local gate](../../../Rule30/LampStopOctaveRankLiteralGate.lean)
accepts every simultaneous replacement of all three operands with
arbitrary cells on either side. The
[physical chain](../../../Rule30/LampStopOctaveRankLiteral.lean)
proves that the original orbit supplies both gates, including when
the first contact bit a is forced. The
[bank](../../../Rule30/LampStopOctaveRankLiteralBoard.lean) uses four
independent weighted input slots. Additional weights scaled by 4096
carry high delay data without changing the low commands.

An [alternative layout](../../../Rule30/LampStopOctaveRankLiteralTail.lean)
protects every letter of an arbitrary suffix through T + 28. Its marker
at contact is excluded from every earlier tick. The suffix still needs
physical transport to another instruction. All the gate positions and
the contact marker move. This is a finite instruction sequence.

```sh
python -m research.general.lamp_stop.octave_rank_literal_replay 1011
python -m research.general.lamp_stop.octave_rank_literal_replay 1011 --flip
python -m research.general.lamp_stop.octave_rank_literal_replay 1 --whole
python -m unittest discover -s tests/python/general -p test_lamp_stop_rank_literal.py
```

The [local replay](octave_rank_literal_replay.py) starts with the
58-cell contact window. Flipping a in the first example changes the
parity from one to zero. The whole-board example is a smaller bank
with a variable a and fixed d, v, w = 0, 1, 1. Its AVX-512 run reaches
contact at tick 1044626.
