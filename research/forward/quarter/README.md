# A changing command with an exact three-tick return

Take **any finite nonzero patch** on the blank background. At each
of infinitely many levels, an earlier result controls a write on a
higher ray. The write takes one to three ticks. Its answer is exactly
the bit loaded at that ray on the next visit. Every second answer
serves as the following level's source, and these source values
alternate forever.

An arbitrary finite sequence of hold/toggle requests can be set on
the first visits across levels. The same orbit also enumerates every
n-bit request exactly once per block of 2^n initial phases. One can
replace any subset of the requested actions by raw source bits or raw
local control bits.

**The clock still forces the later changes.** The sequence is a
recoding of binary counting. These results do not supply a second
independently controlled counter, a queue interpreter or a general
halting test.

[Physical theorems](../../../Rule30/ForwardQuarter.lean) ·
[Changing source](../../../Rule30/ForwardQuarterChain.lean) ·
[Compiler](../../../Rule30/ForwardQuarterProgram.lean) ·
[Replay](forward_quarter.py)

## A four-stage example

Start with a single 1. To set the first four actions to `0110`, use
the finite row after 2,048 ticks as the new initial condition. Its
width is 4,097. Ray j denotes ordinary site t−j at tick t. The table
shows the first visit at each level, relative to this new start.

| Source → target | Source tick | Load | Control ray and tick | Answer tick | Old → new | Action |
| --- | ---: | ---: | --- | ---: | --- | --- |
| 27 → 29 | 0 | 4 | 27 at 4 | 5 | 1 → 1 | hold |
| 29 → 34 | 5 | 10 | 33 at 10 | 11 | 0 → 1 | toggle |
| 34 → 36 | 11 | 16 | 34 at 16 | 18 | 1 → 0 | toggle |
| 36 → 37 | 18 | 25 | 36 at 25 | 26 | 1 → 1 | hold |

The source for the third stage is the preceding 1 on ray 34 at
tick 11. Its local control at tick 16 is 0. The fixed convention
there is to toggle when this bit is zero. Reversing just that bit
in a separate comparison turns the answer at 18 into 1. The ordinary
answer, 0, returns at 4,112, the next load. At tick 18 it also
starts the following stage. This transfer continues without a final
level or a maximum visit count.

For the first stage, the first eight answers are `10011001`. Taking
visits 0, 2, 4 and 6 gives `1010`, precisely the second stage's first
four sources. The receiver samples a changing subsequence here.
[Forward Lanes](../lanes/README.md) instead samples one fixed phase of
the lower sender.

## Why the short write always exists

At level i put P = 1024 × 2^i. Find the first ray r where advancing
by P changes the initial row. Let u be the first changed ray for
2P. Such rays exist since the leading 1 advances by two rays per
tick. The triangular update preserves the leading difference for
all later ticks. Therefore r flips every P ticks, u flips every 2P,
and u exceeds r. The [marker proof](../../../Rule30/ForwardQuarterPoint.lean)
shows that the same positions work for every time shift.

Let B(t) be the bit at u. Advancing by P turns the pair

```text
(B(t), B(t+P))  →  (B(t+P), NOT B(t)).
```

This is a quarter turn through the four possible pairs. The key
step is finding the same turn locally. Write H(t) for the OR of the
two rays just below u. A tick replaces B by B XOR H. Some H(t)
must differ from H(t+P) in any full P-tick interval. Otherwise the
two B values have constant XOR, which contradicts the quarter turn.

The mask H cannot have the five-tick pattern `00100`. The
[pulse proof](../../../Rule30/ForwardQuarterPulse.lean) checks all ten bits
in its backward cone. On the active side of the disagreement there
is therefore another 1 within two ticks before or after. This gives
two three-tick intervals, P ticks apart, with a disagreement at an
end and a second active mask on the same side.

The [turn proof](../../../Rule30/ForwardQuarterTurn.lean) checks the two
four-sample words. There is always a subinterval [L,F] of one to
three ticks for which

```text
B(F)   = B(L+P)
B(F+P) = NOT B(L).
```

The search and the chosen subinterval are unchanged when the
starting phase advances by P. Thus the same dates work on every
visit. At the chosen read, a literal bit J on u−1 or u−2 changes
between phases. With A the earlier source there are fixed signs
M and N such that

```text
Q = A XOR M = J XOR N
B(F) = B(L) XOR Q = B(L+P).
```

All four pairs of A and B(L) occur in every four consecutive
visits. Each level starts at the previous answer tick. It leaves
two ticks for that answer's immediate use before the next load.

## Causality and reuse

Three separate comparisons specify which dependencies are proved.

* At a read with J low, changing J alone reverses the written bit.
  After this read the remaining common masks are empty, `1` or
  `01`. The [single-site proof](../../../Rule30/ForwardQuarterLive.lean)
  checks each possibility.
* At the load, replacing the phase on the band from r through u−1
  reverses the decision while preserving the old target and all
  higher inputs. Both phases give the exact return for **arbitrary**
  initial values at u and above. This comparison may change several
  cells. A lone edit at the earlier source need not generate the
  whole other phase.
* The answer immediately acts on one of the next two higher rays.
  Use u+1 after one tick if u−1 is zero. Otherwise use u+2, waiting
  one tick if u+1 is zero and two if it is one. The indicated ray
  changes by XOR with the raw answer. Flipping just the answer
  reverses the readout and the next load. The other ray may change
  too. [Report and return](../../../Rule30/ForwardQuarterReport.lean) proves
  these statements.

No edits occur in the ordinary orbit. The clock search describes
physical events and supplies no instructions.

## What the compiler can set

At each level choose one of source, local control or action.
Advancing the initial row by P flips that chosen bit and preserves
all earlier chosen bits. Hence the compiler sets one new bit at
a time with either zero delay or P more ticks. For n levels its
final shift is less than 1024 × 2^n. The resulting row still has
finite support.

In fact, for shifts by multiples of 1,024 ticks the first n chosen
observations agree exactly when the shift difference is divisible
by 2^n. The [enumeration theorem](../../../Rule30/ForwardQuarter.lean) gives
every n-bit observation word once in each 2^n consecutive starting
phases of the same row. The dates may vary with the initial phase.
There is no selection of a new calendar between successive visits
to a stage.

## Replay

```sh
python3 -m research forward_quarter --word 0110 --visits 8 --native
python3 -m research forward_quarter --word 01101 --kinds aacss
python3 -m unittest discover -s tests -p test_forward_quarter.py
g++ -std=c++17 -O3 -march=native tests/native/forward_quarter_replay.cpp -o /tmp/quarter
/tmp/quarter
```

The independent C++ check uses no imported schedules. It tests
1,572,864 local pairs with a central drive disagreement, 1,280
full stage visits including comparisons, and sixteen ten-bit
enumerations. The Python native option separately replays physical
cells and edits using `orbit_fast`. These finite checks complement
the unbounded Lean proofs.
