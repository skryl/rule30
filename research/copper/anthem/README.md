# A stationary NAND during the same generated command on all four inputs

One eight-phase [Weave](../../double_relay/bobbin_weave/README.md) program processes
two independent Boolean inputs x and y. On 00, 01 and 10 it enters
a recurring 40-command cycle. On 11 it runs a 48-command cycle and
never produces a high triple. All four queues remain productive.

The same receiver operates **inside the same generated command** on
all four branches. Site zero breaks its 13-tick rhythm exactly on the
three reporting branches. No observer chooses which ticks to inspect.
There is one opportunity prepared when the board is installed.

## The program

The [eight appendants](../../../Rule30/CopperAnthemSource.lean) in phase order
are

```text
0  001000000000
1  000000010000
2  10000000
3  01000000
4  000000100000
5  00000001000000100000
6  empty
7  empty
```

Take R = 2^h. Repeat each letter of `x1y00` R times. Encode each zero
as `10000000` and each one as `01000000`. The queue starts with 40R
bits in phase zero. The first h two-generation sweeps each replace
identical pairs by single letters. At command J = 200(R−1) the queue
holds the five unreplicated records. Nothing is reset between sweeps.

The following transitions use a number before each word to denote
the phase. Each arrow represents a complete two-generation sweep.

```text
00  0/01000 → 4/0100 → 4/00  → 4/0 → 0/0
01  0/01100 → 4/010  → 0/00  → 0/0 → 4/0 → 0/0
10  0/11000 → 4/100  → 0/100 → 4/0 → 0/0
11  0/11100 → 4/10   → 4/10  → …
```

At J+248 all three positive executions have synchronized at `0/0`.
From there high commands have offsets 0, 10, 20 and 34 modulo 40.
The fourth execution reaches `4/10` at J+100. Its aligned generations
[exclude all triples](../../../Rule30/CopperAnthemQuiet.lean), including during
initialization. This is a different Weave table from the standard
Latch interpreter. It shares the terminal singleton dynamics.

## A common physical interval

Choose any n ≥ 0. At K = J+388+240n the raw heads are as follows.
The interval units are absolute binary age divided by 2^K.

| Input | Phase | Raw queue | Head | Occupied age interval |
|---|---:|---|---:|---|
| 00, 01, 10 | 4 | `10000000` | 1 | [517, 2129926) |
| 11 | 4 | `0100000010000000` | 0 | [131591, 131594) |

The positive head is the third high of the triple beginning at K−20.
At least 3+6n earlier complete triples have already passed unreported.
The moving reader has the literal head at every launch through K.
Its unique parse and next move hold indefinitely.

Flipping either input changes the initial age by an odd geometric
factor 1+256+…+256^(R−1) times a power of two. The powers are 2^1
and 2^(16R+1). Each substitution has a [distinct easternmost physical
difference](../../../Rule30/CopperAnthemInputs.lean). The finite patches can
differ at additional sites.

The [Quartet](../quartet/README.md) bisections apply to the complemented
reference trace sampled at this odd factor. Reversing both axes yields
NAND. The [calibration](../../../Rule30/CopperAnthemNand.lean) supplies an odd
rate d at least three. All placement choices use only h and n.
Define one unit of elapsed time as d·2^K base periods. Contact falls
between 131591 and 131593 such units after installation. Its small
phase adjustment fits strictly inside the low command on 11, even
after subtracting the initial age. The [overlap](../../../Rule30/CopperAnthemTime.lean)
holds simultaneously on all four inputs.

## Stationary verdict

On each branch the selected launch cell and the later receiver input
lie on exactly the same right-moving rank. The receiver takes this
single generated bit. For this family it equals the conjunction of
the three genuine raw highs at K−20, K−10 and K. There is no separate
three-sample memory in the plate.

For contact at physical tick T, all four runs agree through tick T+1
at every site at or west of 41. On a positive input, the first
stationary `01` at sites 0 and 1 occurs at D = 259T+331 during command
K+14. The first missed beat at site zero occurs at D+1. On 11 the
spatial word never occurs and the column repeats every thirteen ticks
forever. That execution is in command K+1 at D.

The [ordinary theorem](../../../Rule30/CopperAnthemResult.lean) requires no
edits. In [separate diagnostic copies](../../../Rule30/CopperAnthemVeto.lean),
flipping the authentic launch bit invalidates all original-head parses
and reverses the contact bit. This first edit may also damage the plate.
Flipping just the contact bit on the intact plate reverses the full
subsequent stationary verdict.

**Remaining gap.** This is an unbounded family of synchronized
two-input computations. The sender has one prepared date, chosen by
a very large reference calculation. An arbitrary program whose first
qualifying cycle has no known bound still needs autonomous delivery.

## Checks

```sh
lake build Rule30.CopperAnthemResult
python3 -m unittest discover -s tests -p test_copper_anthem.py
python3 -m research copper_anthem
```

[The replay](copper_anthem.py) executes the actual eight-rule queue
and checks the overlap. Tests also exercise the calibration on small
moving Rule 30 ranks and read site zero every tick in short cones from
contact. Lean covers the full installations and all future ticks.
