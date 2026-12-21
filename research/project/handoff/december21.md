# Rule 30 research handoff, 21 December 2026

**Paused on `main`. All six agents have stopped. Universality remains open.**
The [verified research revision](https://github.com/skryl/rule30/commit/ebb6eade6bfc7db72f0938446b84005aa8f110da)
contains the final Lean and simulator code for this checkpoint.
[Public proof checklist](https://rule30.computer/#proof?route=complexity) ·
[Work in progress](../../../wip/finish-dec21/README.md) ·
[Previous handoff](december20.md)

**Start with the 199-ray bridge.** The working machine can test zero,
report it at a fixed location and retain a running countdown. A
candidate transfer could let that same decision start the next bank
of instructions. Its input and output traces are saved. The transfer
still needs a proof. Keep separate work on five-rule Bobbin, the
eight-rule source and polynomial-cost explicit prediction.

## What would settle universality?

Use one fixed, established universal source and an effective encoding of
its instances into finite changes between two fixed periodic exteriors.
The source theorem may be cited. Verify the Rule 30 construction in Lean.
For an encoded instance x, prove both directions of

~~~text
the source halts on x  ↔  ∃ t, the fixed detector fires on Rule30.run (encode x) t.
~~~

An admissible detector can check a fixed finite word or a fixed local
space-time pattern. It must cover startup and every future tick. An
encoder may prepare the initial row once. A reader that decides when
to sample, follows a generated address, counts sweeps, reconstructs
a queue or installs the next row performs work outside the automaton.
A physical alarm can solve a bounded task perfectly while the universal
simulation is still missing. A diagnostic bit flip tests causality.
The claimed simulation itself must have no edits.

Keep the [original eight-rule source](../../track/spool/forecast.md)
available. It has a single stop bit, but the current physical handoff
between rewrites still needs external work. The smaller
[`0101` case](../../track/spool/settle.md) has decidable halting on
the specified Weave starts. The similar names of the physical devices
below do not establish that they run either source.

## Complexity ladder

The next target for **explicit** Rule 30 prediction is L-hardness.
Given a time t and the 2t+1 explicit bits in the backward cone, predict
the center at t. Require polynomial physical size and time and a
sufficiently weak input reduction. Do not let a costly initializer
solve the source problem.

| Problem | Current evidence and gap |
| --- | --- |
| Regular languages, AC⁰, ACC⁰, TC⁰ and NC¹ | The [uniform positive projection](../../general/complexity/UNIFORM.md) covers NC¹, including the lower circuit classes by standard inclusions. A separate [15-site detector](../../../Rule30/BobbinLogicTailPrimeRotorAcceptance.lean) recognizes compiled true inputs at some time and stays silent forever on false inputs. |
| L | [Partial-function reachability](../../general/complexity/ROUTE.md) already works on one physical row. With 2^d ≥ N it uses 6,792 + 67,800(4N)^d ticks. [Adjacent switching](../../general/complexity/SWITCH.md) would suffice with a polynomial-cost conditional exchange and weak initialization. |
| ⊕L and NL | [Path parity](../../general/complexity/PARITY.md) computes a bit of a matrix product over GF(2). [Directed reachability](../../general/complexity/MIX.md) handles arbitrary branching with shared masks and a permanent success state. The masks are nonuniform. Both costs are still quasipolynomial. |
| NC² and deeper NC, then P | Explicit shared computation at polynomial cost remains the goal. A fixed-width program with all five-state maps and a [30-state program](../../general/complexity/THIRTY.md) are useful components. An unrestricted explicit row is in P by simulation. |
| P and PSPACE from short descriptions | [Binary command or whole-row tables](../../general/complexity/BINARY.md) give P-completeness reading address bits high first and PSPACE-completeness low first, for the specified timed template. The **physical expansion may be exponential**. Lean checks the [orbit reductions](../../../Rule30/ComplexityBinaryEnd.lean). Complexity-class results use standard source theorems and the size arguments in the note. |
| Space-bounded iteration and unbounded halting | Binary-time prediction on finite rings has a PSPACE upper bound. Hardness here is open. Turing universality needs autonomous, unbounded computation and an intrinsic local event. |

The ladder is a research order. No separations of adjacent classes are
assumed. NP, coNP, counting and alternating questions about
[many symbolic starts](../../general/complexity/README.md#questions-about-many-starts)
use different quantifiers from prediction of one orbit. In particular
the binary formula construction above uses one large row. A fixed
15-site alarm also works for the command-table reductions. Its
length-dependent inverse guard has no proved compact whole-row encoding.

## Six restart assignments

### 1. Alarm · use a generated zero decision twice

[Duet](../../general/lamp_stop/CARRIER29_RIM_DUET.md) has an alternating
western tail and a period-35 eastern tail. The fixed 193-site word
starting at −194 appears once iff a computed count k is zero.
For k = 16j the same board executes j arithmetic rounds and a
terminal program. The high bit of the working pair controls the alarm.
A one-cell intervention changes both the report and later arithmetic.
See [Sensor.combined](../../../Rule30/LampStopCarrier29RimQuarterDuetZero.lean)
and [Sensor.experiment](../../../Rule30/LampStopCarrier29RimQuarterDuetSingle.lean).
This probes one installed decision.

1. Run the [saved fixture checker](../../../wip/finish-dec21/alarm/README.md).
   The four main cases cover terminal C and idle, each natural and edited.
2. Convert the saved chunks to a proof with `Field.Pair.Prime.parts`.
   The candidate needs 199 rays. The 148 chronological trits should be
   common before the outgoing flag. Case A fails on this plate.
3. Compose the flag with `Return.runBank`. Try the 16r+1 encoding and
   eight copies per bank command. Preserve the older pending rounds
   and test independence from the fresh bank data.
4. Establish whether a generated bank can supply another such bank
   without a new prepared segment per step. Explicitly test coexistence
   with the stationary receiver. The candidate presently uses the
   same contact in an alternative layout.

### 2. Address · make the larger register programmable

[Epoch](../../bobbin/logic_return/Prime.md) separates a low digit
from a quotient. In [Memory.hierarchy](../../../Rule30/BobbinLogicTailPrimeEpochInfinite.lean)
one fixed row has period-20 east and period-6 west. For every
p = 2^(k+4), some width m ≤ 48p has identical moving register
contents at ticks 7+24i and 7+24j exactly when i ≡ j mod p.
All these observations use the same orbit. The first four cells
[update every beat](../../../Rule30/BobbinLogicTailPrimeEpochInfiniteGate.lean)
by (A,B,C,D) ↦ (¬A, B XOR A, ¬C, D XOR NAND(A,B XOR C)).
This is a fixed counter evolution. The finite variant has a moving
terminal detector.

**Next** find a second selectable 24-tick operation preserving the
higher register classes. Test restoration of the twelve-trit clock
`Q = 200212201220` and the ability to use the updated count again.

### 3. Five · carry a score into a later command

[SixPulse.Input.first and faithful](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryLayout.lean)
put a weighted formula score on a literal-input board with a fixed
240-cell periodic western supply. The six cells starting at −wall−48
first show `111101` at distinct times for distinct scores in the
same program. **Every input rings.** Recovering a numerical score
requires reading the time. On the two-tick-earlier tape a generated
bit for floor(i/6) mod 2 selects a whole extra pulse at repeated
contacts. The rest of the plate restores the pair.

The [native replay](../../../wip/finish-dec21/five/README.md)
checked all twelve offsets on constant programs, then all four
assignments of a single two-input program.

**Next** move the intervention proof to the two-tick-shifted board.
Search for equal-gain plates that change a later independent control
state. Keep the signal distinct from a halt alarm and the five-state
register distinct from the five-rule source.

### 4. Eight · close the larger register and its input interface

[Latch](../../track/spool/spindle_portal_shade_latch.md) realizes all
256 two-bit state maps at 47 ticks and 68 rays per slot. Register edits
propagate through the rest of the script. With m input records and k
commands its cost is 161+495m+47k ticks. The script is fixed before launch.

[Rotor.visit](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorScript.lean)
adds an independent flag to a four-way count for eight live states on
nine rays. Two noncommuting commands preserve the partition into
even and odd indices up to exchange. A [separate wall theorem](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorWall.lean)
moves all eight states one cell west every two ticks indefinitely on
a periodic supply. The finite script and the wall have different
hypotheses. Neither is a full eight-rule Bobbin simulation.

**Next** prove clipping and input projection for the eight-state
script. Use the [saved search and state order](../../../wip/finish-dec21/eight/README.md)
to find a command breaking the partition and test a handoff from
the script to the repeating supply.

### 5. Grid · connect the moving break

[Repeated carry](../../general/grid_revisit/MAJORITY_SCAN.md) preserves
all count residues at selected moving cells. With marker zero, after
startup a pair alternates between 00 and 01 forever on zero count.
On positive counts the least significant set digit forces a break.
The pair moves one site west per tick and its launch depends on the
computed value. A reader currently has to locate it.

**Next** feed the actual break to a stationary receiver or use it as
an arithmetic branch. Preserve the other count digits. Prove silence
before launch, during all ordinary transitions and on infinite runs.

### 6. Logic · remove the five-rule source horizon

[The bounded source theorem](../../bobbin/logic_return/CyclerTwin.md)
covers any partial binary Turing table, a chosen K and all finite
starting tapes. On the original binary FIFO, bit 2 at sweep 244n+91
reports halting by move n for every n ≤ K. Control words depend on K.
Sweeps are external queue boundaries. The [unbounded criterion](../../../Rule30/BobbinLogicReturnCyclerTwinCriterion.lean)
has no known passing family. [The compact division](../../bobbin/logic_return/CyclerCompact.md)
reads a second digit with a changed suffix.

[Front.limited](../../bobbin/logic_return/CyclerTwinBudget.md)
forces f ≤ 6, h ≤ 2, g+z ≤ f+h ≤ 8 at the stopped controller cuts.
[The search through tail length 23](../../bobbin/logic_return/CyclerTwinFold.md)
found no passing stopped front. These are necessary conditions for
one proposed certificate.

**Next** [synchronize the two reverse searches](../../../wip/finish-dec21/logic/README.md)
with t = g+z ≤ 8 and exact output lengths t+1, t+26 and t+51.
Keep a source-level proof of unrestricted recurrence separate from
the physical Rule 30 transfer and fixed alarm.

## Reproduce the checkpoint

Work on `main` in [skryl/rule30](https://github.com/skryl/rule30).
Use Lean 4.19.0 as pinned in `lean-toolchain`, Python with the
[project requirements](../../../requirements.txt), a C++ compiler and
Node. See [the build guide](../../../guide/build.md) for setup.
The accelerated runners select AVX-512 or AVX2 where supported.
Use the scalar reference for small independent comparisons.

~~~sh
git status --short --branch
git pull --ff-only origin main
make orbit_fast hidden_tile_pin preload_fast
python -m wip.finish-dec21.alarm.check_fixture
python -m wip.finish-dec21.five.check_replay
python -m research.general.lamp_stop.carrier29_rim_duet 1011 --repeat
python -m research.track.spool.spindle_portal_shade_latch 11 0213 1302 0130
python -m research.general.grid_revisit.grid_revisit_majority_scan
python -m research.general.complexity.mix --vertices 4
python -m research.general.complexity.merge_alarm --graph --size
python -m research.general.complexity.binary x all:x --stream
python -m research.general.complexity.binary x exists:x --stream
~~~

The [two-vertex alarm replay](../../general/complexity/MIX.md#exact-costs-and-checks)
uses 24 pin copies and a fixed detector at sites 0–14. On AVX-512
the self-loop gave no match through tick 9,265,822. The edge to the
target first matched at tick 9,265,774. Omit `--size` to repeat the full physical
check, which took about 43 minutes. The all-time claim comes from
[Lean](../../../Rule30/ComplexityMixAlarm.lean). Use `--stream` on large
binary tables unless you intend to allocate the expanded row.

~~~sh
lake build
lake env lean tests/Namespace.lean
make site-check
git diff --name-only c451dec7^..ebb6eade -- 'tests/python/*/test*.py' |
  sed 's|/|.|g;s/\.py$//' |
  xargs env RULE30_DUET_DOCK=1 python -m unittest
~~~

At `ebb6eade`, the full build and namespace audit passed for 629,193
Rule30 theorems, with only `propext`, `Quot.sound` and
`Classical.choice` in their dependencies. This count includes private
lemmas. At [`611d541c`](https://github.com/skryl/rule30/commit/611d541c7c0b00b7013f496f3eeb60b4c0fdc76f)
Lean resolved all 149,015 names in [tests/Audit.lean](../../../tests/Audit.lean)
after removal of six obsolete references. Individual axiom checks passed
for the 1,354 new entries and the batches affected by the cleanup.
All 136 tests passed in the 30 recently changed Python suites, including
the optional large Duet replay. The site checks passed for 208 structure
entries and 2,515 links. All 280 memory and readback circuits matched
independent replays across 4,668 rows.

The [research archive](../../../wip/finish-dec21/README.md) includes a
dated prior-art review. Check the review revision before
using it for newer results.

## How to resume

Use six workers if the same collaboration is requested. Keep one
integrator responsible for `Rule30.lean`, `tests/Audit.lean`, the
generated research indexes and pushes. Compile and audit each new
module, add it to both central files, and run
`python -m research.catalog` when notes or scripts change. Never import
drafts from `wip` into the proof tree. Recheck an ordinary trajectory
before relying on a modified one. During active work the requested
cadence was to push changes to main at least every 15 minutes, report
all six tracks hourly and update the public proof checklist at important
milestones. There are no background agents or scheduled jobs to resume.
