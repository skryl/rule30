# Finite tests for reusable arithmetic

A finite program in [Trio](Trio.md) unfolds its calls in advance.
The [valuation program](../../../Rule30/BobbinLogicReturnValuationProgram.lean)
sets a specific target for eliminating that budget. It has two control modes
and five relevant transitions. A single reusable implementation would separate
the two classes of its unary promise at every input size.

The new Lean result gives an exact finite test for **bounded meeting** on
every population size. We still need a working pair of registers. All
statements here concern the five-appendant binary source. They supply no
new physical readout or universality claim for Rule 30.

## How to try a pair of registers

Assign each mode its own register `(p, L, U, R)`. At input size `n` this
stands for a sweep beginning at cursor `p` with the ordered high positions
`L U^n R`. The underlying binary encoding is `Radix.tape`. Cursor, unit and
both flanks may differ between modes. For each row let `x` be the input
register with the indicated count, and `y` the proposed output register.
The variable `n` ranges over **all** natural numbers.

| Mode | Input count | Target |
| --- | --- | --- |
| Scale | 5n+3 | Scale at 6n+3 |
| Scale | 5n+4 | Strip at n+3 |
| Strip | 5n+3 | Strip at n+3 |
| Strip | 5n+1 | Remain live, cursor 0 and one high at residue 0 |
| Strip | 5n+4 | Drain, cursor 0 and no highs |

Select a finite list of pairs `(i,j)` for that row, each at most `t` on
either side. The test compares the state after `i` sweeps of `x` with the
state after `j` sweeps of `y`. This allows the transient part of a controller
to change. For example, with `j=1` the source can reach the state just
after the target's first sweep. The sweep counts refer to autonomous source
execution. The test provides no runtime input.

[AffineTest.checked](../../../Rule30/BobbinLogicTailAffineTest.lean)
proves the following procedure necessary and sufficient for a meeting on
every `n` using some pair from the menu.

1. Set `M = 5^(t − floor(t/3))`.
2. For each `0 ≤ d < M`, find a pair that matches **both** `n=d` and
   `n=d+M`. Different residues can use different pairs.
3. Accept only if every residue succeeds.

The proof uses the source [affine decomposition](../../../Rule30/BobbinLogicRadixAffine.lean).
For any fixed times and residue, each side is a fixed register in the
remaining quotient. Two equalities at any distinct quotients force equality
at every quotient, even when block boundaries disagree. This follows by
cancelling fixed prefixes and suffixes, then reducing conjugacy of positive
powers to conjugacy of one copy. If the finite menu covers every quotient,
some pair succeeds at two distinct quotients and consequently covers them
all. This converse is why testing the same pair twice is complete.

[AffineTest.verdict](../../../Rule30/BobbinLogicTailAffineProgram.lean)
propagates such meetings through a whole terminating arithmetic program.
The two terminal states are fixed under further sweeps.
[Valuation.Test.uniform](../../../Rule30/BobbinLogicTailValuationTest.lean)
specializes the result to these five transitions. No bound on the **number
of arithmetic calls** occurs in the conclusion. The finite bound on the
cost of each meeting can make direct enumeration expensive.

## Fast rejection of the known cursor paths

[Valuation.Test.normalized](../../../Rule30/BobbinLogicTailValuationClock.lean)
gives a cheaper necessary test for the original fixed-clock construction.
Here both registers use the existing Trio prefix and each mode needs one
common controller `C`. Write `send 0 C = (r,W)`. On lane `i` the first
required cursor change is from `i+1` to `i+2`, forcing `r=1`. All subsequent
cursors are determined by the translated word `W+(i+1)` modulo five. Its
length is the normalized mass of the controller. This check allows the
final controller payload to be arbitrary. A subsequent asynchronous
meeting can supply the rest of the transition.

The native search joins prefixes and suffixes of `W` in the middle.
Each added symbol permutes a short tuple of cursors, so the suffix search
runs backwards from the required exits. Every joined word is replayed on
the complete cursor histories. `scale` uses lanes 0 and 2. `strip` also
uses lane 1. Run from the repository root.

```sh
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/tail_meet.cpp -o /tmp/tail_meet
python -m research.bobbin.logic_return.bobbin_logic_return_tail_meet strip | /tmp/tail_meet strip 23 6
python -m research.bobbin.logic_return.bobbin_logic_return_tail_meet scale | /tmp/tail_meet scale 23 9
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_meet.py
```

| Mode | Normalized mass | Cursor positions indexed per lane after the first | Partial matches | Full matches |
| --- | ---: | ---: | ---: | ---: |
| Strip | 0–23 | 6 | 333 | 0 |
| Scale | 0–23 | 9 | 1,016 | 0 |

These counts are native search results. The Lean proof covers the
mathematical reduction. The search takes about 1.2 GB at mass 23 and
examines no controller of greater normalized mass. It leaves different
schedules, registers and the general meeting criterion open.

## Partial-sweep exchanges

The [exchange program](Rotate.md) has two controllers, middle and
last. The four exchange codes in [the replay](bobbin_logic_return_rotate.py)
share the first 32 positions of each pair of incoming and outgoing
histories. Concatenating a later payload cannot change an earlier cursor.
Thus an inexpensive common rejection test uses these prefixes only.

The `pair` mode accepts arbitrary two-arm histories with a common root
shift. It tested each controller independently at normalized mass 0–23,
indexing nine positions per lane after the root.

| Controller | First cursor change in the two lanes | Partial matches | All 32 positions |
| --- | --- | ---: | ---: |
| Middle | 4→0 and 0→1 | 5,587 | 0 |
| Last | 0→2 and 1→3 | 2,965 | 0 |

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_meet middle | /tmp/tail_meet pair 23 9
python -m research.bobbin.logic_return.bobbin_logic_return_tail_meet last | /tmp/tail_meet pair 23 9
```

This bounds those particular prescribed paths even when the output
controller can be completely different. The conclusion concerns a
controller that must support both arms. A route requiring only one arm
at a specific label can evade it.
