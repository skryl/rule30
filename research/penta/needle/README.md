# One free input cell, two generations, one stationary alarm

[One.causal](../../../Rule30/PentaNeedleAlarm.lean) gives a fixed Rule 30 row
with exactly one free initial bit, at site 201565. Two rounds of a
cyclic tag computation lead to a shared moving read. Changing just
the second-generation head there reverses the stationary verdict
on **both** inputs. The alarm reads site 2 on every tick from zero.

| Free bit | Tape | At tick 2338, site 203896 | First 00 ends | After flipping only that contact |
|---|---|---|---|---|
| 0 | 10 | 0 | 406225 | never |
| 1 | 01 | 1 | never | 406225 |

Each positive result is also the first missed high of an 11-tick
cycle. Each negative result follows that exact cycle forever.
`One.signal` includes the prefix before the diagnostic edit in all
four verdicts. An ordinary run has no intervention.

## Actual source events on the row

The fixed appendants are `10`, `01`, `0`, `1`, `00001`. Command
numbers start at zero. On a low delete the first bit. On a high
also append the command's word.

| Tape | After command 0 | After 1 | After 2 | After 3 | After 4 |
|---|---|---|---|---|---|
| 10 | 010 | 10 | 00 | 0 | empty |
| 01 | 1 | 01 | 1 | 1 | 00001 |

The second tape returns to its command-four state after five more
commands. All original bits have been consumed by command 2. The new
pair equals the old pair. Now its high issues another appendant,
leaving a second-generation singleton at command 4. The active
commands are 0 and 2 on the first tape, 1 and 3 on the second.

[One.only](../../../Rule30/PentaNeedleWall.lean) describes the common initial
row. After 162 ticks the five needed moving ranks coincide with
a six-one header at phases 29 and 30 respectively. A strobe is
8 ticks. Tap distances are 1, 2, 4, 7 and 8. A sample of tap i
at strobe t occurs at physical time u = 162 + 8t and site
201566 + u − distance(i).

| Tape | Head strobes | First write masks at ranks 2 and 3 | Second write mask at rank 4 |
|---|---|---|---|
| 10 | 0, 32, 64, 208, 272 | 10 at strobe 16 | 1 at strobe 160 |
| 01 | 0, 8, 68, 96, 272 | 11 at strobe 48 | 0 at strobe 224 |

[Contacts](../../../Rule30/PentaNeedleContacts.lean) proves the strobe
sequence by following the actual reads. [Writes](../../../Rule30/PentaNeedleWrites.lean)
proves both appends and all three mask visits. The final singleton is
at the same site and tick on both inputs.

[Film](../../../Rule30/PentaNeedleFilm.lean) checks 3901 successive open
centers on both westward paths, followed by the inverter's last open
center. All earlier pairs on the two receiver boundary rays agree
through tick 6238. The [common strip method](../bridge/README.md) applies.
[Dual](../../../Rule30/PentaNeedleDual.lean) and
[Switch](../../../Rule30/PentaNeedleSwitch.lean) give the general verification
and two-sided physical intervention theorems.

## The binary moving reader

The [clock](../../../Rule30/PentaNeedleClock.lean) applies to arbitrary cyclic
tag tables. Its external state is the head rank k, first unused rank e,
and strobe t. Initially k and t are zero and e is the input length.
The initial value of rank i is its mask Mᵢ. The invariant at a command
with queue content w is

    e = k + length(w)
    t = 2k · 2^e + Σ (w[i−k] XOR Mᵢ) · 2^i     for k ≤ i < e.

A rank i complements across 2^i strobes. Thus the actual cell at rank k
at strobe t supplies the head. Use that bit to choose an appendant v
and let e' = e + length(v). If v is nonempty, read all its masks at
strobe (2k+1) · 2^e'. Each is on its own rank. The low e bits of t,
with bit k cleared, carry the surviving queue. Add the appendant bits
XOR their measured masks at their assigned positions. Replace the high
term by 2(k+1) · 2^e'. The two operations in each command are strictly
chronological. No additional tape is kept by the observer.

[Train](../../../Rule30/PentaNeedleTrain.lean) installs any given word by
choosing a phase less than 2 raised to its length, using only the word.
[Universal](../../../Rule30/PentaNeedleUniversal.lean) connects this external
clock to both five-phase compilers. For Fixed it detects true exhaustion
by k = e. For Pulse it reads a positive report after every cutoff on
any cofinal selection of reports exactly for terminating machines.

**Scope.** The generic clock uses unbounded external arithmetic,
including two indices alongside time. The stationary alarm is proved
for the stated pair and its own fixed installation. Its common strip
was designed for this contact using the two source histories. The test
shows direct sensitivity to the second-generation singleton. It does
not show that the orbit performs the clock arithmetic or that earlier
mask choices mediate every effect of the input on the alarm. A
stationary alarm for arbitrary termination times remains open.

Run `python -m research penta_needle --full` with `orbit_fast` to check the
generated requests and all four stationary scans through 406225.
Without `--full` the script checks the two source paths and edits.
Lean proves each infinite negative verdict.
