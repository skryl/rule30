# A generated answer drives all future visits of the three-cell strip

[Carousel](../../forward_loom/carousel/README.md) generates three adjacent bits A,B,C
from any specified Rule 110 layer of the input. Its gate returns two of
them with a new answer H = R(A,B,C). The handoff below puts **all three
returned bits B,C,H** into the [short strip](../reel_three/README.md)
on the same Rule 30 orbit. From then on, the strip computes another
Rule 110 update every six ticks, with zero boundaries. There are no
further raw-input queries.

One version uses Carousel's original final gate. A second version
exposes the answer itself at a one-site write contact. They have the
same arrival time and location.

## A causal test at the answer itself

Use raw input 00101 and layer 1. The three generated operands are 111,
so H is 0.

| Event | Ordinary tick | Site | Value |
| --- | ---: | ---: | --- |
| Original gate answer | 123799 | −57131 | 0 |
| Alternative gate answer | 123747 | −57107 | 0 |
| First strip visit in either version | 124126 | −57283 through −57281 | 110 |

The ordinary strip stays at 110. In a separate run reverse just the
alternative answer at tick 123747, site −57107. The strip now goes
111, 101, 111, 101 indefinitely. No other change is made. The carried
operands still arrive as 11. The changed right operand affects the
middle bit on the next update.

This test works for either answer whenever the carried B,C are both
high. The answer in that context is NOT A. Replacing H by either
value yields the entire corresponding strip trajectory. The right
bit retains the replacement forever. The theorem makes no such
one-cell claim for the other contexts.

## The physical conversion

Write the input window at site i of layer d as A,B,C. The gate output
(B,C,H) can take only five values. The same western controls handle all
five. Two versions of the computation use the following fixed commands.
The strings are keys of the [Holly](../../hidden_tile/holly/README.md) register.
A key expands to one, five or three elementary commands.

| Path | Final gate after the input rotations | Alignment |
| --- | --- | --- |
| Ordinary | Carousel solve, 42 commands | 0000000220000100, 24 commands |
| Editable answer | 02000100101200002000, 38 commands | 21100100000000, 28 commands |

The ordinary answer and its two companions appear at Holly offsets
4,6,7 in the order B,C,H. The second gate instead gives NOT B, NOT C,
H at consecutive offsets 5,6,7. For B=C=1 the ten low sites are
515 or 643, differing only at offset 7. There is a separate proof
that the two extra bits needed when lowering 643 are present.

After alignment a 24-site command 16738796 acts for 15 ticks.
Its output moves nine sites west.

| Returned triple | Aligned Holly label | Eleven-site strip code |
| --- | ---: | ---: |
| 000 | 3 | 80 |
| 011 | 6 | 1776 |
| 101 | 2 | 1520 |
| 110 | 0 | 942 |
| 111 | 5 | 2032 |

Every input shares this command and the entire remaining western
half-line. The five-state check accepts arbitrary eastern extensions.
The alignment is injective on the five reachable labels.

## Timing and scope

Take any final Carousel window k starting from layer d, so i = j+k
for first site j. Let M be Carousel's `answer d k`, measured in
elementary commands. In the ordinary version H is at tick 13M, site
7−6M. In the editable version replace M by M−4 for that contact.
In either version take

    T = 13M + 327
    J = −6M − 153

At tick T+6n, read sites J−4n+8 through J−4n+10. They give the
nth Rule 110 update of the three-cell strip initialized by B,C,H.
The ordinary gate also permits all eight substitutions at Carousel's
three incoming contacts. Each replacement reaches a valid strip.
Replacing the inputs by their original values leaves the whole
trajectory unchanged.

The source uses raw sites j−d−1 through j+k+d+1. It can query copies
of them multiple times before the last gate. Depth and final window
are fixed on installation. A finite replay through strip visit n needs
only the initial sites from −19(M+24)−24−10n through 9. The unlimited
trajectory has an eventually periodic western exterior.

This joins three live results, including a value from the next layer.
The strip has fixed width. The returned triple is a mixture of two
layers, so later strip visits do not reproduce the evolution of the
whole original line.

## Checks

```sh
make preload_fast orbit_fast
lake build Rule30.DoubleRelayReelResultRun
python3 -m research double_relay_reel_handoff 00101
python3 -m research double_relay_reel_handoff 00101 --result
python3 -m research double_relay_reel_handoff 00101 --flip
python3 -m research double_relay_reel_handoff 00101 --replace 011
python3 -m unittest discover -s tests -p test_double_relay_reel_handoff.py
```

Lean namespace `Rule30.DoubleRelay.Reel.Handoff` contains the following.

* [Handoff](../../../Rule30/DoubleRelayReelHandoff.lean) certifies the local
  adapter, including the Carousel substitutions.
* [Carousel](../../../Rule30/DoubleRelayReelCarousel.lean) proves `inputOnly`,
  `exit`, `sweep`, `trialRun` and `unedited` on the complete source.
* [HandoffPeriod](../../../Rule30/DoubleRelayReelHandoffPeriod.lean) proves
  eventual periodicity and the finite replay bound for the ordinary path.
* [Result](../../../Rule30/DoubleRelayReelResult.lean) checks the alternative
  physical contact and its substitutions.
* [ResultRun](../../../Rule30/DoubleRelayReelResultRun.lean) gives the absolute
  coordinates in `Result.answerAt`, `Result.sweep`, `Result.only`,
  `Result.edited` and `Result.right`.
