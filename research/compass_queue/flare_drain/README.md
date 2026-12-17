# A stationary clock for cyclic tag exhaustion

On the family below, the first missing high at **site 2** occurs at
the exact source command that empties the queue, using one fixed
conversion from command count to tick. Watch site 2 on every tick
starting at zero. Compare each bit to the one eleven ticks earlier.
Equivalently, report the second of two consecutive zeros. Both
detectors work with no timing input.

The cyclic appendants are **1, 0, 01** in that order. The second
appendant is a single zero. A true head in that phase initiates a
sequence of rewrites that actually empties the tape. A head at that
phase alone is insufficient to prove exhaustion on arbitrary inputs.

## Inputs and the default raw layout

Choose d ≥ 0, put m = 3d+1, and supply a word

```
001 b₀01 b₁01 … bₘ₋₁01 bₘ
```

where at most one editable bit b is zero. Its length is 9d+7. The all-one
choice runs forever. The m+1 single-zero choices produce **m+1 distinct
exhaustion times at that same length**.

Let S = 286(3+7d) and n = m+1. Use the [Cut double-spaced
layout](../flare_cut/README.md), translated S sites east. Its
period-143 west and zero east stay unchanged. The patch starts at 9+S.
The head read pin is P = 10+S. For each i between 0 and m, set

```
cell(i) = S + 22 + 286(m+2+i)
```

to bᵢ. All remaining cells are common at this length. In particular,
a single physical bit changes the live seed to any halting seed. The
encoder copies individual input bits. It performs no search for a
zero, source simulation or choice of report time.

| Input | Zero at physical site | Trial tick at P = 868 | First empty step | First missing high at 2 |
|---|---:|---:|---:|---:|
| 0010011 | 1738 | 1740 | 19 | 3471 |
| 0011010 | 2024 | 2312 | 22 | 4043 |
| 0011011 | none | every trial misses | never | never |

The third row repeats `01111011111` at site 2 forever. The first two
rows have the same trace as the third until their respective breaks.

## Generated candidates and the drain

Take the input with bᵢ = 0 and put k = m+2+i, j = 3k+1. Before this
command the source agrees with the Relay table on every appendant
actually used. A full first pass writes a pair 01 for every 001 and
a triple 101 for every 101. After the leading short block and the
following rotations, the tested bit is at index 3(i+1) in the concatenated
writes, counting from zero. The entire residual is `1(101)^m`.
It consists of generated symbols.

| Commands completed | Phase | Queue |
|---|---:|---|
| j | 1 | `1(101)^m` |
| j+3m+1 | 2 | `(001)^m 0` |
| j+6m+1 | 2 | `0^(m+1)` |
| j+7m+1 |  | `0` |
| j+7m+2 |  | empty |

Starting at phase 1, each group 110 writes 001. The trailing one
writes 0. In the second pass each group 001 at phase 2 writes 0.
The final pass consumes all remaining zeros. The nonempty penultimate
state rules out any earlier exhaustion because empty is absorbing.

On the all-one choice the queue enters a nonempty cycle. At each
phase-one comparison after all original symbols have been consumed,
the source reads a generated zero. The pin is high on every such
comparison and low on the preceding tick.

## Timing and causal checks

In the default layout a trial occurs at 24+572k. The logical step
clock is

```
stamp(u) = 572 floor(u/3) + 39 (u mod 3).
```

The candidate pin holds the complement of the tested head.
A successful trial sends a westward wave. Translating by S sites
adds exactly 2S ticks of travel and preserves the initial phase.
The first missing high therefore comes at

```
24 + 572k + 15 + 2S = stamp(j+7m+2).
```

The theorem holds at every command. Exhaustion by command u is
equivalent to at least one missing high through tick stamp(u).

Two separate intervention experiments compare the same pair of
ordinary runs.

* On the live row flip only P at the positive row's trial. Every
  site-2 sample up to and including the first missing high agrees
  with the positive row.
* On the positive row flip only P at that trial. Its entire site-2
  column now agrees with the live row, forever.

The live installation also accepts this test after **arbitrarily
many** genuine generated zero readings. At any trial k with
3k+1 ≥ 9d+7, flipping P produces the first loss at 24+572k+15+2S.
The earlier samples are unchanged. Each intervention starts from a
fresh copy. The ordinary detector never edits a row.

## Scope and alternate layout

The source proof follows the complete queue through exhaustion.
The physical proof establishes the candidate readings and the delayed
report. During the last two rewrites it uses wave travel as a delay
of the required duration. It does not establish that those later
residual queues are stored in independently reusable Rule 30 cells.
The installation exploits the single-zero input family. Arbitrary
cyclic tag programs and unbounded writable storage remain open.

A compact layout uses [Panel](../flare_panel/README.md) with S
and the 572-tick stride both halved. It gives the same command-level
correspondence and later pin interventions. The exact one-cell
initial change is a theorem for the default layout.

## Reproduction

```sh
lake build Rule30.CompassQueueFlareDrainRawEdit
python -m research compass_queue_flare_drain 0010011
python -m research compass_queue_flare_drain 0011011 --edit 3
python -m research compass_queue_flare_drain 0010011 --edit 3
python -m research compass_queue_flare_drain 0011011 --edit 53
python -m research compass_queue_flare_drain 0011010 --compact
python -m unittest discover -s tests -p test_compass_queue_flare_drain.py
```

Python records the physical column first and then checks the direct
cyclic tag trajectory. Lean proves the unlimited statements. Under
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain`, see `packet`,
`turning`, `discarded`, `exhaustion`, `quiet`, `Raw.correct`,
`Raw.byStep`, `Raw.timed`, `Raw.single`, `Raw.generated`,
`Raw.causal`, `Raw.veto` and `Raw.indefinite`.
