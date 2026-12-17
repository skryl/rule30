# Seven serial contacts for a cyclic tag step

The same fixed command block reads the current three-cell queue, decides
whether to append and serializes the next queue. Each emitted digit is
accepted at the corresponding input on the next return. A one-cell change
to an emitted digit can switch an infinite nonhalting run to a halting one.
Changing the corresponding input **on the next turn** gives the same
alarm dates.

The storage limit is three bits. The source theorem uses the
[Holly queue](../../../Rule30/HiddenTileHollyQueue.lean) domain. The empty tape
and all words of length at most three ending in 1 have distinct
right-zero-padded representations. Every tape along the source trajectory
must fit, including all intermediates. This leaves unbounded storage open.

## One return

The period is 69,537. The instructions are fixed by the appendant alone,
independently of the initial word and every branch result. Here H W C is
the padded input and A B D is the padded output.

| Contact | Tick | Site | Incoming digit |
| ---: | ---: | ---: | --- |
| 0 | 60,474 | 4,190 | H |
| 1 | 61,800 | 3,578 | W |
| 2 | 63,126 | 2,966 | C |
| 3 | 64,452 | 2,354 | H and appendant nonempty |
| 4 | 65,778 | 1,742 | A |
| 5 | 67,104 | 1,130 | B |
| 6 | 68,430 | 518 | D |

The first three accepted digits feed the decision. When the fourth
contact is low, the remaining queue is the old tail. When high, the
controller appends the whole rule word to that tail. It emits the result
on the last three pins, which feed the stationary cells 4, 6 and 7, with
the first cell complemented. The next three input pins read them in the
same order. The normal run needs no edits. In a diagnostic, **all 128**
choices of the seven accepted bits preserve the unread western program.
Outside the source domain the hardware still writes the first three
padded digits and cannot distinguish trailing zeros or retain overflow.

A register enters the flight at tick 59,241. Each contact uses 84 routing
commands followed by the 18-command [Toggle](../../hidden_tile/holly_toggle/README.md)
gate. The 78-command exit gives 7 × 102 + 78 = 792 commands. The novel
middle route takes the two remaining input bits and the accepted enable
to the first output contact. Eight kernel-checked command witnesses suffice,
one per padded appendant. A search on the nine Holly packet phases tracked
the eight old labels, allowing merges exactly when their required targets
coincided, and used nine-step rotations for padding. All seven exposures
are equally spaced by 1,326 ticks and 612 sites west.

## A delayed test in both directions

Use the six appendants ε, 01, ε, 011, 001, 11 and initial tape 11. The
unmodified orbit stays nonempty, its detector stays silent and the column
at −850 repeats every 417,222 ticks. On **every turn n = 3 + 12k** the
current tape is 1 and the generated result is 011. The following
experiments all begin with exactly this orbit and each clears just one
live high cell. All other cells at that tick stay unchanged.

| Intervention | Physical change | First detecting turn |
| --- | --- | ---: |
| Cancel append | Turn n, tick 64,452, site 2,354 | n + 1 |
| Change emitted middle digit | Turn n, tick 67,104, site 1,130 | n + 4 |
| Change the same digit at next input | Turn n + 1, tick 61,800, site 3,578 | n + 4 |

The second experiment changes 011 to 001, followed by 01, 1, then the
empty tape. The third has 011 at the station but reads 001. From the next
return onward these two experiments have exactly the same sensor trace.
A detecting turn r gives an alarm at 69,537 r + 965 and every later
return has an alarm at that same offset. There are no other alarm ticks.
Both the spatial word and the single-column word have this property,
including temporal windows crossing the intervention.

## Lean and replay

Modules begin with `Rule30.DoubleTapePentRadixSeven`. The namespace is
`Rule30.HiddenTile.Holly.Home.Radix.Seven`.

- The base module and `Path` certify the program and its stationary return.
  `Trio` and `Turn` prove the contact laws, especially `Round.seven` and
  `Round.fullyEdited`.
- `Link` proves `Ready.serial`, `.changeInput`, `.changeBranch` and
  `.changeOutput`. `Queue` proves `Loaded.observe`, `.branch`, `.vertical`,
  `.spatial`, `.heartbeat` and `domain`, using the project's `Simulation`
  for ordinary `CTS.next`. Repeating programs share periodic exteriors
  across the different initial tapes.
- `Veto` proves `Ready.matched` for either value substituted at the
  middle output or the following middle input. `Restart` proves
  `Restart.spatial` and `.vertical` on the entire intervened trajectory.
  `Six` proves `Six.quiet`, `.generated` and `.experiment` for the
  delayed tests.

```sh
RADIX_SEVEN_FULL=1 python3 -m unittest discover -s tests -p test_double_tape_pent_radix_seven.py
python3 -m research double_tape_pent_radix_seven 11 8 --flip 3 5 --scan
python3 -m research double_tape_pent_radix_seven 11 8 --flip 4 1 --scan
python3 -m research double_tape_pent_radix_seven 11 8 --flip 3 3 --scan
```

The script builds the whole western prefix before running, then compares
the samples on a single Rule 30 cone against the source. Indices are
zero-based. The first two scans start their alarm at tick 487,724 and
the last at 279,113. The replay checks every complete temporal window
in its finite prefix. The Lean result applies for arbitrary k and time.
