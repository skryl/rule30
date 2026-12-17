# Four-state input transducers on a single Rule 30 path

[Short](../east_lamp_short/README.md) compiles every transition in eleven
slots using the same marker and half the elapsed time.

Fix any deterministic transition on four states with binary inputs.
Both input branches can be arbitrary maps. This gives **65,536
ordered pairs of maps**, including the cases in which one branch
is reversible and the other loses information. The transition table
may also change at each step according to a prescribed program.

Choose an initial state (a,b) and a bit stream d. The compiler builds
one Rule 30 row. The two eastern sites +209 and +219 hold a and b.
The western program, including the input encoding, is independent of
a and b. The far east from +698 may be arbitrary. No edits occur
during the computation.

## Observation

Use the same path as the [Lamp reader](../east_lamp_reader/README.md).

    x(t) = −12 − floor(6t/13)

Let z(i) be the current bit at x(t)+i. At **every** tick pack the 45
sites z(−38) through z(6), westernmost first in the low bit. When the
integer equals 23943106602816, the two unchanged sites z(76) and z(81)
are the new state, in that order. The detector reads 47 sites in
a fixed 120-cell interval. It takes no program, history or clock phase.

If q₀ = (a,b) and q_{j+1} = F_j(d_j,q_j), then for any fixed set S of
accepting states the detector fires exactly when

    t = 187427 + 188760j    and    q_{j+1} ∈ S.

This equivalence holds for all ticks, including startup, with no other
hits. The path is computable in constant word operations from t alone.
The two port dates below give a simpler periodic benchmark.

| Quantity for step j | Tick | Offset from x(t) |
|---|---:|---:|
| First output bit | 182052 + 188760j | +517 |
| Pair and marker | 187427 + 188760j | +76 and +81 |
| Second output bit | 190632 + 188760j | +517 |

The [state theorem](../../../Rule30/DrumEastLampBranchMachine.lean) proves
`trajectory` and `physical`. [Transducer](../../../Rule30/DrumEastLampTransducer.lean)
proves `clock`, `pair`, `accepts` and `classifiedPair`. All theorem names
on this page belong to `Rule30.DrumEast.Lamp.Branch`.

## What the input controls

An ordinary [Gate](../east_lamp_gate/README.md) sends (A,B) to (B,g(A,B)).
It does not read a fresh input. The existing front input writes
A XOR (B AND d). Both choices of d preserve all four states.
The new [restriction route](../../../Rule30/DrumEastLampBranchCheck.lean)
writes A when d = 0 and A AND B when d = 1. A single pin can now select
a permutation or a map of rank three with the same western suffix.
The two possible polarities use distinct five-command routes.
`mixedRank` and `intervention` certify this action on both branches.

A search constructs [seven-slot recipes](../../../Rule30/DrumEastLampBranchShift.lean)
using ordinary binary gates, front inputs and restrictions. Each recipe
realizes one ordered pair (g₀,g₁) of Boolean truth tables. Its effect is
(B,g_d(A,B)). The opcodes are common to the two input choices. Lean
checks all 256 recipes on every old pair and both inputs. Each uses
at most two conditional slots and excludes ordinary gate 6.

Three such shifts implement two independently specified four-state
maps by the [three-gate construction](../east_lamp_logic/README.md).
For desired result (U,V), they prepare (U XOR V,U). The reserved
22nd slot applies gate 6 and restores (U,V). It also produces a
[unique marker](../../../Rule30/DrumEastLampBranchGuard.lean). The
[local computation](../../../Rule30/DrumEastLampBranchMarker.lean) checks
the two state bits in its neighborhood.

The incoming bit uses **at most six literal copies per transition**.
Each conditional slot at index i takes the raw bit at initial site
−10546 − 12540i. Slot i = 22j + 7k + r uses d_j when instruction r
of recipe k is conditional. The used positions depend on the table,
independently of the bit stream and starting state. Earlier commands
fix the sign of each input and a five-command choice cancels that
sign. Unconditional slots need no such copy. See `source`, `copies`
and [Program](../../../Rule30/DrumEastLampBranchProgram.lean).

## Generated answers are reused

The initial program does not contain a trace of the machine's states.
[Feedback](../../../Rule30/DrumEastLampTransducerFeedback.lean) proves `reuse`
directly between two physical marker observations. The later pair
equals the next transition applied to the earlier pair and the next
input. A separate experiment changes only the generated second port
at tick 190632 + 188760j. The theorem `future` proves that **every**
later observed pair follows the same remaining program and inputs,
starting with the altered second bit.

For example, choose reset on zero and increment modulo four on one.
The first coordinate is the low counter bit. With both startup bits
zero, `countHits` proves that the accepting state 11 appears precisely
for prefixes whose terminal run of ones has length three modulo four.
This exercises the ability to merge states on just one input branch.

There are two live state bits and a preloaded program. The result is
limited to four states. It does not give an unbounded active store,
an input stream generated internally by the machine, a stationary
observer, or a universal computation.

## Finite words

[Finite](../../../Rule30/DrumEastLampTransducerFinite.lean) gives two versions.

* `backgrounds` and `finiteHits` use a blank right tail and an
  eventually periodic left tail. After n transitions the program
  switches to a repeating quiet instruction. All later ticks are
  free of false hits.
* `support`, `finiteLiteral` and `patchHits` use zeros on both sides of
  the finite interval [−10641 − 275880n, 697]. Every tick from zero
  through 7247 + 188760n is certified. Later ticks are outside this
  finite support guarantee.

## Replay

The Python convention packs the output on input state i = 2a+b
into bits 2i and 2i+1 of an eight-bit map. The identity is e4,
reset is 00 and increment with a as the low bit is 1e.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_transducer 1 --a 0 --b 1
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
PYTHONPATH=. python scripts/drum_east_lamp_branch.py | cmp - Rule30/DrumEastLampBranchTable.lean
lake build Rule30.DrumEastLampTransducerFeedback
```

The one-step example scans 196,008 ticks. It sees state 11 once,
at tick 187427. The independent finite check `verify()` in
[the replay](drum_east_lamp_transducer.py) checks the 256 recipes
and all 65,536 composed pairs. Only a selected orbit is evolved for
the long every-tick replay.
