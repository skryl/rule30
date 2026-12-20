# Comparing two inputs and releasing a growing register

These results concern the original five-appendant binary Bobbin **source**. The
binary proofs include every consumed low bit. Transferring an arbitrary one of
these initial words to an ordinary Rule 30 orbit with a fixed physical alarm
remains a separate problem. No universality claim follows from these gates.

## Model

A sweep removes exactly the bits present at its start. Every high appends the
word for that command phase. The phases advance modulo five on lows as well.
At a sweep boundary, store the next write position `p` and the positions of
the remaining highs, each modulo five. In this representation one sweep acts
on the digits from left to right.

| Input digit | New digits | New write position |
|---|---|---|
| 0 | p | p |
| 1 | p+2 | p |
| 2 | p+1 | p |
| 3 | empty | p+1 |
| 4 | p+2, p+3 | p |

An empty digit list means that no highs remain. One more sweep exhausts any
remaining lows. [The FIFO proof](../../../Rule30/ForwardLoomBobbinFifo.lean)
connects these calculations to actual binary commands.

## Facing stacks

[Mirror](../../../Rule30/BobbinLogicTailMirror.lean) starts at write position
two. Each operand is framed separately. A zero becomes `10`, a one becomes
`11`, and a terminal `0` follows. Both stacks start with a final digit two.
Process the frame from the end back to the beginning. Substitute every existing
digit according to the corresponding column below. For a one, append `22`
to the left stack or prepend `222` to the right stack so the new markers face
each other.

| Digit | Left substitution | Right substitution |
|---|---|---|
| 0 | 220222 | |
| 2 | 222202 | 332333 |
| 3 | | 333323 |
| 4 | | 333233 |

The first sweep converts the facing markers to threes. The second consumes
them and advances the write position by zero, two, three or five. Equal bits
therefore expose both previous stacks with write position two. On a mismatch
the two possible orders lead to different permanent behaviors.

| Comparison | Intrinsic binary behavior |
|---|---|
| Left smaller | A whole-tape cycle, including the command phase |
| Equal | Exhaustion |
| Left greater | Unbounded tape length, with every remaining marker preserved |

The first distinction costs four sweeps per compared data bit. A proper
prefix is detected in two further sweeps. Equal words of length k take
4k+4 sweeps to remove all highs. The encodings are exponential in the depth
of the framed word. [Source](../../../Rule30/BobbinLogicTailMirrorSource.lean)
proves the comparison and [Raw](../../../Rule30/BobbinLogicTailMirrorRaw.lean)
proves the outcomes. The implementation compresses repeated binary subwords
in a directed acyclic graph and applies the five literal appendants.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror 011 010
```

## Writing and reading age

At position four with no digit three, every three sweeps transform each
digit d other than one into `1 d` and keep each one unchanged. After N such
rounds every marker carries N newly generated ones. Removing all ones recovers
the original marker list. This holds at every age by
[Retain](../../../Rule30/BobbinLogicTailMirrorRetain.lean).

Two suffixes can change the write position after this growth. Define the
substitution H(d) as r copies of three, one zero and 5−r copies of three,
where r = d+1 modulo five. One position-four sweep of H(d) emits d and
restores the write position. Applying H repeatedly supplies a countdown.

In [Release](../../../Rule30/BobbinLogicTailMirrorRelease.lean), either
suffix is empty or carries a single three under 3N−1 layers of H. With two
signals, the write position becomes one at age N. The next sweep turns the
generated ones into threes. The following sweep consumes them, adding N
to the position before reading each marker. For marker i, numbered from
one, the resulting digit modulo five is 3+iN for a zero or 2+iN for a two.
[Read](../../../Rule30/BobbinLogicTailMirrorRead.lean) proves the full
readout. With fewer signals, a nonempty list of these markers stays live.

All 32 Boolean predicates of the age modulo five have a
[verified marker list](../../../Rule30/BobbinLogicTailMirrorMask.lean).
Mask m accepts age N if bit N mod 5 of m is set. At a positive multiple of
five, a separate [payload code](../../../Rule30/BobbinLogicTailMirrorLaunch.lean)
can resume any given binary source state, up to its exact FIFO representation.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_release 30 2 1 1
```

## Independent expiry dates

In [Race](../../../Rule30/BobbinLogicTailMirrorRace.lean), the two input
suffixes can have **different** countdown lengths. Choose each positive
age independently. The left script is `3333` and the right script is
`2222323322122232`. For a script D and age N, append a three to H(D)
and place this whole word under 3N−1 further layers of H.

The first expiry occurs at age min(x,y). At that sweep the memory contains
the newly grown one-runs. There are two possible continuations.

* If x and y differ, the earlier signal changes the phase seen by the
  unexpired signal. By the next sweep, the remaining timer digits belong
  to the live position-four alphabet. They cannot fire again.
  [Suppression](../../../Rule30/BobbinLogicTailMirrorRaceStop.lean) checks
  both orders and proves survival on any nonempty marker list.
* On coincidence, the two scripts leave the register at position one.
  The [reader](../../../Rule30/BobbinLogicTailMirrorRaceRead.lean)
  accounts for the exact suffix `122323323` after the next sweep.
  [RaceMask](../../../Rule30/BobbinLogicTailMirrorRaceMask.lean) provides
  32 marker lists with exhaustion exactly when x=y and the chosen bit of
  the common age is set. [RaceProgram](../../../Rule30/BobbinLogicTailMirrorRaceProgram.lean)
  instead launches any supplied source state four sweeps after coincidence
  at a multiple of five. Its marker prefix depends only on the desired
  state. Each suffix depends only on its own age.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race 30 2 2
python -m research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race 30 2 7
```

Both runs generate the same age-two register. The first exhausts after
6,642,393 binary commands. The second enters the permanent live alphabet at
sweep seven. The Python runner checks the write position and alphabet directly
on the compressed binary orbit.

The Lean APIs use zero-based delay parameters n for positive ages n+1.
The command-line examples use positive ages throughout. Both countdowns
consume exponential space in their selected ages. The constructions show
how a signal can rewrite a pending signal and select a continuation. They
still consume the timers, and no unbounded regeneration of this controller
has been established.
