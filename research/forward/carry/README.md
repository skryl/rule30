# A physical write returns as the next input

One 38-cell initial patch on a blank line supports infinitely many
levels. At each level, on each visit, an old controller output chooses
A over its partner B. A toggles, B stays put. The new A chooses
which of C and D to toggle. This second write leaves both A and B
in place. **The next visit loads exactly the written A.** It writes
the opposite value and makes the opposite second choice.

At the same phase, the next level's first site holds or toggles
according to this written A and a fixed mask. This is a physical
carry between levels. All the dates, addresses and masks are fixed
by the initial program and the level. No interventions are needed.

[Physical proof](../../../Rule30/ForwardCarry.lean) ·
[Return map](../../../Rule30/ForwardCarryCycle.lean) ·
[Carry](../../../Rule30/ForwardCarryTransfer.lean) ·
[First report](../../../Rule30/ForwardCarryRead.lean) ·
[Replay](forward_carry.py)

## A direct example at short distances

With Y = 1 the first changed ray after 2^18 ticks is 39. After
2^19 ticks it is 41. On these small examples a separate finite
search gives an operation at rays A = 39, B = 40, C = 42 and
D = 41. Here D is also the next level's first ray.

| Launch tick | ABCD at launch | At launch + 222 | At launch + 626 | Relay target |
| ---: | --- | --- | --- | --- |
| 0 | 0000 | 1010 | 1000 | C |
| 262,144 | 1001 | 0000 | 0001 | D |
| 524,288 | 0011 | 1011 | 1001 | C |
| 786,432 | 1000 | 0011 | 0010 | D |
| 1,048,576 | 0000 | 1010 | 1000 | C |

The C and D inputs to the relay are the values in the middle column.
Read A and D there. From one row to the next, A always toggles.
D toggles just when A was zero. The resulting pairs 10, 00, 11, 01
then repeat. The short dates in this table are direct finite checks.
The infinite theorem uses the uniform long-distance schedules below.

## One orbit and every level

Use the 38-bit [launch program](../../../Rule30/ForwardReachRoot.lean) with
Y either bit and Q = 1. Ray j means site t−j at tick t.
At level i set Pᵢ = 2^(12840+i). Find the first ray sᵢ where the
row after Pᵢ ticks differs from the start. The search is finite.
Ray 37 starts high and the front advances by two rays per tick.
A known bit 4,255 positions behind the new front is high too.

The row returns through sᵢ−1. The update on any ray is its old bit
XOR a function of earlier rays. Consequently for **every time t**
the rows at t and t+Pᵢ agree before sᵢ, and differ at sᵢ. The
first changed ray for the doubled period is strictly farther away.
The [pulse proof](../../../Rule30/ForwardCarryPulse.lean) proves these
statements without simulating large powers.

Each multiple of Pᵢ is a launch for level i. At every positive
launch the last eight ticks have just toggled the controller's Z
from 0 to 1 on ray 8 while preserving Y. There is a blank interval
from ray 38 through sᵢ−1. This time the first changed ray itself
is A. The levels use the following physical schedule.

1. Load when the front has advanced for floor((sᵢ−39)/2) ticks.
   A is still its launch value. Its partner B is the next ray.
2. The arriving command toggles A, preserving B. Reversing just
   the command at launch in a comparison keeps the full load
   unchanged and toggles B instead.
3. With A now high, toggle C. With A low, toggle D. Both A and B
   survive this operation. The pair CD uses the following two
   rays in a fixed order for this level.
4. Load again one period later. The antiperiod forces this A to
   equal the preceding write, for either value of the original A.

A [32-entry table](../../../Rule30/ForwardCarryTable.lean) covers every
distance. The latest relay is 1,675 ticks after the load. Each
operation finishes before the next launch. The
[gate proof](../../../Rule30/ForwardCarryGate.lean) checks arbitrary
four-bit inputs. The [visit proof](../../../Rule30/ForwardCarryVisit.lean)
supplies the infinite return law.

## Persistent data and what the next level sees

At any write replace all four bits arbitrarily in a diagnostic
copy. Every subsequent write on that level is still governed by
one fixed permutation of the four bits. Its inverse recovers
the original record at any later visit. This is a uniform
[return invariant](../../../Rule30/ForwardCarryCycle.lean). A and B are
preserved through the relay. B, C and D may change during the
long gap to the next visit.

With just A flipped at a write, every subsequent relay choice
reverses. Flipping just B changes the stored B forever and leaves
the choices intact. This is about which target changes. The
target values themselves may also differ on the comparison orbit.

Read A at the write and U at the first site sᵢ₊₁ of the next level
on that same row. The next write on level i satisfies

```text
A′ = NOT A
U′ = U XOR (A XOR M).
```

M is fixed for the level and this observation phase. This is binary
increment on a low bit A XOR M and a high bit U. Across two visits
U must invert because its own antiperiod is 2Pᵢ. Thus its two
successive update masks differ and are selected by the alternating A.

[controlled and switched](../../../Rule30/ForwardCarryTransfer.lean) allow
either value of U. Substituting the opposite phase of the code
on rays sᵢ through sᵢ₊₁−1 changes A, leaves U alone and reverses
U's next update. This comparison can involve several sites.
It is separate from the single-site comparisons for the local relay.
The stations can overlap, and their write dates can differ.

## An exact test using the two relay targets

Encode a nonnegative count c by the finite row after c·P₀ ticks
of the same seed. One P₀ interval advances this count by one.
For successive i observe the operation starting at Pᵢ₊₄ on that
encoded input. Record a hit if D changes between the write and
the relay. The observation intervals are strictly ordered and
do not depend on c.

The [read theorem](../../../Rule30/ForwardCarryRead.lean) proves

* The first i observations are silent exactly when 2^i divides c.
* The first hit is at i exactly when c is divisible by 2^i and
  not by 2^(i+1).
* At c = 0 there is no hit at any level. Every positive c gives a
  hit, with no bound on the first hit over all finite inputs.

This detector reads two physical samples per level. Its addresses
and dates vary. It detects positive count on this particular
encoding. It does not decide halting for a general program.

## Checks and limits

```sh
lake build Rule30.ForwardCarry
make orbit_fast
python3 -m research forward_carry --exponent 18 --visits 8 --native
python3 -m research forward_carry --far 0 --data 11 --native
python3 -m unittest discover -s tests -p test_forward_carry.py
g++ -O3 -march=native -std=c++17 tests/native/forward_carry_replay.cpp -o /tmp/carry
/tmp/carry
```

The independent C++ run checks 2,048 long-distance writes across
all gap classes, then uses direct short-distance schedules at
exponents 18 through 24 for both controller seeds. It checks
224 possible return states, 112 visits and 256 count inputs.
The Python command with `--native` also checks the first operation
in physical site coordinates using `orbit_fast`.

**Remaining gap.** This is still a counter with a forced clock.
The primary input alternates, the two-target choice follows it and
the level periods double. There is no general mechanism here for
a program to choose whether to increment a counter or which
independent counter to update. Universality remains open.
