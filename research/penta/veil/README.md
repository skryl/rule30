# One external clock for the five-rule queue

[Veil.fixed](../../../Rule30/PentaVeilUniversal.lean) gives one moving Rule 30
reader for all two-counter jobs compiled by [Pulse](../tempo/README.md).
It starts at zero for every job. From an opening date it reads the
actual head cell. If the command writes, a second visit to the orbit
supplies one bit for each new position. The next opening depends on
those readings. The same operation repeats indefinitely.

* The installation is a finite patch with zero tails. Its endpoints
  depend only on the input length. A common three-bit panel seed
  `101` suffices. A larger panel can also hold the fixed program.
* The loader uses only the initial word. It neither follows tag
  successors nor calculates the results of future comparisons.
* The reader knows the panel, the five appendants and Pulse's fixed
  set of reporting command numbers. It receives no source instance,
  input length, estimated halt time or list of appointments.
* A reported high occurs exactly when the source machine terminates.
  Every sufficiently late reporting command then produces a high.
  The queue itself keeps running.

**This is an external observer.** It uses the unbounded current date,
finds its octal digits, calculates moving positions and schedules
later visits. The update rule is fixed. Its successive dates depend
on the observations. The proof does not supply a Rule 30 circuit
performing those calculations or a stationary alarm for all jobs.

## How the orbit supplies each bit

Use a [Queue panel](../../compass_queue/overview/README.md) with period P. Write fᵣ(a)
for the raw bit on tap r of its stream at strobe a. This tap
complements across a shift by 2ʳ and repeats across 2ʳ⁺¹.
Starting the board at phase s therefore supplies fᵣ(s+t) at
ordinary tick P·t and site P·t + tap(r).

Let m be the initial number of bits and R(m) = (8ᵐ−1)/7.
Address i uses tap r = 3i+1, full period Hᵢ = 4·8ⁱ, and mask

    Mᵢ = fᵣ(s + Hᵢ − ((4R(m)+1) mod Hᵢ)).

The [loader](../../../Rule30/PentaVeilBoot.lean) chooses s so that the first
m masks equal the literal input bits. It also uses the spare taps
3i to encode the last-position flag at strobe 16R(i). At each tap
in order of increasing r, it keeps s or adds 2ʳ to obtain the
required bit. All earlier tests remain fixed. The final s is at
most 3R(m). Only the m initial addresses and their flags are fitted.
Later masks come from the same ordinary orbit.

For a header of length d the [finite patch](../../../Rule30/PentaVeilPatch.lean)
occupies sites −2(P·3R(m)+1) through d+1. It is the panel seed
evolved for P·s+1 ticks in the frame moving right. In the example
P = 32 and d = 1.

## Reading the date

The [walk](../../../Rule30/PentaVeilWalk.lean) begins at t = 0. While the
low octal digit is zero it checks the next flag. A low advances t
to 8t+16. A high advances t to t+2, which is exactly 2R(m).
This handles nonempty inputs, including all compiled Pulse jobs.
The [opening dates](../../../Rule30/PentaVeilFace.lean) use the following
digits, with the least significant digit at address zero.

| Slot | Pending | Consumed |
|---|---|---|
| Initial | 2 | 3 |
| Generated bit equal to its mask | 6 | 7 |
| Generated bit different from its mask | 4 | 7 |

Count low odd digits to get the command number k. The octal width
is the next free address e. Count initial digits from the set
{2,3} to recover m. None of these integers needs to be passed to
the next command. The first opening has m copies of 2 on every
input of that length.

## One command

Read tap 3k+1 at t + 8ᵏ. The [phase calculation](../../../Rule30/PentaVeilRead.lean)
gives the actual logical head bit. At a pending 2 or 6 the strobe
is congruent to −(4R(m)+1) modulo Hₖ, so the tap returns Mₖ.
At a 4 it differs by half the period and returns the opposite bit.

A low drops the head. A high also selects the appendant at k modulo
the program size. If its length L is positive, visit taps 3i+1 for
e ≤ i < e+L, all at the single strobe

    4 × 8^(e+L−1) − (4R(m)+1).

Each Hᵢ divides the first term. These raw readings are exactly Mᵢ.
They occur [strictly after the head and before the next opening](../../../Rule30/PentaVeilStep.lean).
Compute the next date by adding 3 × 8ᵏ for digit 4 and 1 × 8ᵏ
otherwise. For each new bit add 6 × 8ⁱ if it matches the corresponding
reading and 4 × 8ⁱ otherwise. There are no carries. A zero-length
append makes no mask visit.

[Veil.slot](../../../Rule30/PentaVeilSlot.lean) proves that every generated
symbol is later read on the very same moving ray that supplied its
mask. [Veil.reads](../../../Rule30/PentaVeilRun.lean) also works with a direct
loader omitting the startup flags when the first date is provided.
These are observations of a phase-selected trajectory. The Rule 30
row is unedited throughout. The reader calculates which future visit
constitutes a write or a head read.

## A generated bit at a shared appointment

Use the two appendants `00` and `01`. Input `10` exhausts after four
commands. Input `01` repeats its full configuration after two.
With the [zero-start loader](../../../Rule30/PentaMatchBoot.lean) the phases
are 10 and 24. Both runs see low at tick 0 on site −9 and high at
tick 512 on site 488, setting the same first opening at strobe 18.

| Input | Opening strobes | Write masks at tick 64,352 | Generated heads |
|---|---|---|---|
| 10 | 18, 3475, 3483, 3547 | 00 | 00 |
| 01 | 18, 19, 3483, 3547 | 01 | 01 |

The fourth command is a **generated** bit in both cases. It is read
at tick 129,888, site 129,849. Knowing the command number and current
date cannot distinguish these two readings. The full earlier dates
do distinguish the jobs. The direct loader has a different common
appointment at tick 97,120, site 97,081.

## Replay

```sh
lake build Rule30.PentaVeilUniversal Rule30.PentaMatchBoot
python3 -m research penta_veil
python3 -m research penta_veil --direct
python3 -m unittest discover -s tests -p 'test_penta_veil.py'
```

The replay uses the exact Rule 30 recurrence on a right-moving
suffix. The matched examples also use an independent native replay
in ordinary coordinates through the shared read. Tests cover the
two-phase example, nine other small tables, and a phase-three write
from the five-appendant family. They do not materialize the large
fixed universal program. Its correctness is the Lean result.
