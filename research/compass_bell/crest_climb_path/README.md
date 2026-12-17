# Direct queries on a growing 14-phase computation

[Climb.Path.certificate](../../../Rule30/CompassBellCrestClimbFrame.lean)
keeps the [Climb](../crest_climb/README.md) installation,
two-cell detector, exact comparison timing and all-input domain.
It gives a second passive reader. To answer a request for
a padded cell in generation d, this reader follows **one base-21
path of length d**. It never generates an earlier frame, runs
the cyclic queue or constructs a comparison schedule.

The display is an external calculation from one finite window.
The physical alarm remains the first 01 at sites 0 and 1, observed
on every ordinary tick. The results concern the fixed Climb table.

## From one window to one address

Let i be the elapsed number of comparisons. On a live pass
boundary a centered observation of radius 16 + 2N + 2000i
suffices to recover the original N-bit tape and i. The [Dial
reader](../crest_dial/README.md) performs that inversion.

Two lengths and a stride identify the pass. L₀ counts the
initial ones at phase 3 or 10 plus one. L₁ counts the ones
at those phases in the initial token projection plus one.
To get this second statistic, inspect at most three fixed
tokens per raw one with a running phase. Take S = L₁ when
N is divisible by seven, and S = 1 otherwise. Then

    i = 0                              for d = 0
    i = L₀                             for d = 1
    i = L₀ + L₁ + (d − 2) S            for d ≥ 2.

[ClimbAge](../../../Rule30/CompassBellCrestClimbAge.lean) proves inversion
by one integer division, even past the last installed comparison.
This uses only line sizes. Neither operand stream is needed.

For padded address j, the root is at floor(j / 21^d). The
remaining d base-21 digits select successive children in the
21 padded positions of a single appendant. An absent parent
or a zero generates only gaps. A high emits the table entry
for its own phase. The phase and signed rank of its child
are also determined locally.

## Why one path works

Give U weight +1, D weight −1 and E weight zero. In the raw
input, the rank before a position is the sum of weights of
the appendants of all earlier ones. The initial registers are
q = N mod 14 and R = total projected rank. The first child block
of a root with prefix rank r starts at phase

    lane(q, r) = (q + 7 (r mod 2)) mod 14.

Subsequent aligned generations use the same calculation with
the current q and R. If p = floor(q / 7), update both the
chosen prefix and the whole tape by the same rule

    F(r) = floor((5r + p) / 2).

The next registers are q' = lane(q, R) and R' = F(R).
The next child block starts at rank F(r) and phase
lane(q', F(r)). To find a chosen child, add the charge of
only the earlier highs in this local appendant. Negative
prefixes use floor division. The delimiter contributes zero
at both phases, including when its marked rule writes nothing.

For misaligned starts the second generation may still contain
bits. Its values require only the phase at the parent. By
generation three every padded position is empty. The stationary
phase uses a second sum of the fixed projections of individual
raw ones. No generated queue is stored.

[ClimbWalkPath](../../../Rule30/CompassBellCrestClimbWalkPath.lean)
proves that equal initial registers and equal root keys imply
equal answers. [ClimbFrame](../../../Rule30/CompassBellCrestClimbFrame.lean)
proves that the physical window gives either the correct answer
or no answer, with guaranteed success at the stated radius.
The slot identities even hold on the total abstract scan past
a mark. Physical readout is guaranteed only at live boundaries.

The external cost of reading the archive depends on its physical
age. After that step, the path uses a constant number of growing
integer registers and d digit selections. Rendering an entire
frame still outputs max(1,N)·21^d slots.

## Checks

```sh
lake build Rule30.CompassBellCrestClimbFrame
python -m research compass_bell_crest_climb_path --depth 1 --slot 66 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_climb_path.py
```

The example recovers bit one in generation one at phase zero.
Tests compare against independently scanned frames on every
tape through length 11 and on longer aligned tapes. Three
individual queries at depth 1,000 exercise positive and
negative prefix behavior and a delimiter without constructing
the full padded output.
