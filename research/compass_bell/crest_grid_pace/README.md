# Thirteen ordinary ticks per binary cyclic tag command

[Pace.sim](../../../Rule30/CompassBellCrestGridPaceSimulation.lean)
uses the period-533 comparison medium with **two exceptional
cells**. Every command occupies exactly 13 ticks, including
command zero and all commands of an infinite silent run.

For a command j reached before any earlier mark,

* at tick 13j+10, sites 0 and 1 are zero,
* on visits to phase 15, site 2 at that tick is the actual
  binary tape head,
* at tick 13j+11, the two sites 0 and 1 read 01 exactly
  when this command marks.

The physical detector reads 01 on those two sites **every tick**.
The first occurrence is at offset 11 of the first marked command.
Negative runs never give this word. In separate diagnostic orbits
[Pace.intervene](../../../Rule30/CompassBellCrestGridPaceHead.lean)
forces either next verdict by setting just site 2 at offset 10.

## The source table

The [Grid table](../../../Rule30/CompassBellCrestGridBase.lean) is a
36-phase binary cyclic tag system, with only phase 15 marked.
Each token has exactly one high, at its zero-based offset.

| Token | Length | High offset |
| --- | --- | --- |
| C | 12 | 0 |
| G | 24 | 1 |
| U | 18 | 2 |
| D | 18 | 3 |
| P | 36 | 4 |
| Q | 36 | 5 |
| V | 18 | 10 |
| W | 18 | 16 |
| N | 36 | 11 |
| X | 36 | 7 |

On a high at the following phases the corresponding words
are appended. All other appendants are empty.

| Phase | Output |
| --- | --- |
| 24 | C |
| 1 | G |
| 20 | U |
| 3, 15 | D |
| 4 | PQ |
| 5 | QP |
| 11, 29, 10, 34 | N |
| 28 | V |
| 16 | W |

Use h ≥ 1, H = 2^h, 0 ≤ m < H and 0 ≤ n ≤ H. The
[Pace tape](../../../Rule30/CompassBellCrestGridPace.lean) is

    C^(3^h) U^m D^n N^(H−n) V^n N^(H−m) W^m G^(3^h) P X^p.

[GridPair](../../../Rule30/CompassBellCrestGridPair.lean) implements
the signed reduction from [Split](../crest_split/README.md)
with fixed total length. Each surviving U or D writes 18 bits
on each side. Each eliminated symbol writes zero bits on the
forward side and 36 bits of padding N on the mirrored side.
Padding persists during the reduction. Erasing it commutes
with each pass. The P and Q tail doubles by Thue–Morse
substitution. X is deliberately inert and disappears on the
initial pass.

Ignoring X, each of the first h passes has length

    36 (3^(h−i) + 2H + 2^i),    i = 0,…,h−1.

Let F(h) be 15 plus the sum of these lengths. Set K(0) = 1
and K(h+1) equal to the larger of floor(F(h+1)/129)+1 and
K(h)+2^h+1, as in [Canal.Split](../../../Rule30/WatchHeadCanalSplit.lean).
The number of trailing X tokens is

    p = 43 (K(h)+m) − floor(F(h)/36).

At the start of the next pass, one remaining C takes 12
commands. The literal D high at phase 15 appears exactly
when m < n. On every other input this visit reads zero
and the tape subsequently grows forever without a mark.
The candidate command is

    J = F(h)+36p = 15+129·12 (K(h)+m).

[GridPaceActive](../../../Rule30/CompassBellCrestGridPaceActive.lean)
proves that every live command has a nonempty queue.
After the comparison, negative runs visit pure Thue–Morse
tapes of length 36·2^(h+1+k) for every k.

## Physical encoding

Only the high counts at offsets 0, 2 and 3 modulo six are
read. These recover 3^h, m and n. The [encoder](../../../Rule30/CompassBellCrestGridPaceRead.lean)
ignores X altogether. Let D(h,z) = 12 (K(h)+z). Flip exactly

    533 D(h,n) + 55
    533 D(h,m) + 61

in the unbounded periodic medium. Each position depends on one
operand and the common clock. The first physical 01 occurs at
206+1677 D(h,m) = 13J+11 if m < n. Otherwise the physical lock
persists forever. Installation uses no comparison answer,
timed launch, evolving edit, western cutoff or future head list.

The command relation is single-valued on full live rows.
[Nonregularity](../../../Rule30/CompassBellCrestGridPaceRegular.lean)
holds for any predicate of the raw binary source tape agreeing
with the result on all valid tapes beyond any fixed height.
This statement concerns the source representation. The order
of defects can itself be read by a finite scan of the installed
patch, given the background phase.

The timing match uses a restricted source language with an
explicit inert suffix chosen from h and m. The result is one
generated strict comparison. The full queue is related by a
passive simulation and no general physical queue update or
universality is claimed.

## Checks

```sh
lake build Rule30.CompassBellCrestGridPaceRegular
python -m research compass_bell_crest_grid_pace 1 0 1
python -m research compass_bell_crest_grid_pace 1 0 0 --edit
python -m unittest discover -s tests -p test_compass_bell_crest_grid_pace.py
```

The first example marks command 4659 after 129 earlier visits
to phase 15. The first physical report is at tick 60578. The
second example changes just the gate controlling a silent tie.
The ordinary silent orbit has no edit. The replay checks a
literal binary deque against the independently evolved Rule 30
trace and scans for the alarm at every recorded tick.
