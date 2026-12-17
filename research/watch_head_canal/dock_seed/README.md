# A generated 1 writes the marked child

Use the [Dock](../dock/README.md) detector on sites 0 through
14 every ordinary tick. Load the appendants 1 and the empty word,
with phase one marked. A single finite strip, a western wall of
period 533 and an eastern tail of zeros supply **all seven input
tapes of length at most two**. The same first trial works on every
nonempty finite input. The new case is 10. Two successive
generations of actual generated data participate in its first alarm.

| Tape | Tick on common orbit | Site on common orbit | First alarm relative to start |
| --- | ---: | ---: | ---: |
| empty | 2 | −64 | never |
| 0 | 10 | −64 | never |
| 1 | 14 | 32 | 98 |
| 00 | 74 | 0 | never |
| 01 | 106 | 32 | 6 |
| 10 | 78 | 768 | 7090 |
| 11 | 110 | 800 | 770 |
| 001 | 842 | 768 | 6326 |

The initial condition for w takes the common row at its raw age
2 times launch(0,w), then translates the listed site to zero.
For w of length L, the site is 16 times body(tail w) plus 12
times 8^L times the first bit, minus 64. The empty tape uses first
bit zero. This is an input-dependent placement. The same formula
covers all entries, with no intervening rewrites or pin corrections.

## Physical route on 10

| Command | Tape | Tick | Tap | Site | Cell | Action |
| ---: | --- | ---: | ---: | ---: | ---: | --- |
| 0 | 10 | 0 | 1 | −765 | 0 | append 1 |
| 1 | 01 | 770 | 4 | 0 | 1 | phase-one miss |
| 2 | 1 | 818 | 7 | 32 | 0 | append 1 |
| 3 | 1 | 7090 | 10 | 0 | 0 | first alarm |

Tap data uses complemented bits. The last command leaves the tape
empty at tick 8114. At tick 818 the generated parent lies 32 sites
east of the readout. Changing this one cell suppresses every alarm
through tick 7090 and changes the child cell there from zero to one.
Changing only the original head at tick zero also does both.
The interventions are separate diagnostics. They carry no guarantee
of valid edited commands or later silence.

For any suffix v, the complete state after the first write on 1v
equals the complete state after the short first deletion on 0v1.
This explains the extra 001 entry. The two trajectories agree from
their first trials at 770 and 6 respectively, including the parent
at 818 or 54 and the child at 7090 or 6326.

## Local qualification and scope

At the first trial, site zero is tap 4 and site −7 is tap 5.
The latter distinguishes an empty tape from a real zero. Reading
18 bits from site −7 gives 191361 for empty, 191360 for zero and
191248 for one in little-endian order. Before this trial site 10
stays zero. An additional local function `Space.sample` reports
tap 4 and its bit on a nonempty record, or tap 10 on a later positive
signature. It uses only site −7 and sites 0 through 23, with no
elapsed time, phase or initial row as input. On 10 and 001 it gives
exactly the two phase-one contacts through the first alarm. The
three silent entries above have just one real contact between them,
the zero on 00 at tick 6.

The plain 15-site detector has a **false alarm on 000 at tick 1022**.
The additional qualifier rejects this occurrence. Its behavior on
000 after that tick is open. The construction does not handle
arbitrarily many successive trials, or provide a general compiler.

## Proof and replay

Import `Rule30.WatchHeadCanalDockSeedSpaceResult`. In the
`Sentry.Canal.Dock.Seed` namespace, `placed` and `forward` give
the finite encoding. `firstGate`, `Space.visit` and `Space.firstRead`
are uniform in the input. `moves`, `generation`, `parent` and
`removeOrigin` give the route and diagnostics. `works` proves
equivalence to marked-source reachability and the raw moving report
on all tapes of length at most two. `merge`, `supplied`, `pairAlso`,
`fails`, `Space.track`, `Space.trackSupplied` and `Space.rejects`
give the extra cases and limits.

Run `python -m research watch_head_canal_dock_seed 10` for the unedited
trace and both diagnostics. Replacing 10 by 001 or 000 exercises
the extra examples. The replay checks a finite cone of the common
row and the terminal lock. Lean supplies the infinite continuation
and all-time negative results.
