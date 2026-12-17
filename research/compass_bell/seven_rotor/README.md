# Regenerated requests after any number of earlier opportunities

A single installed row has arbitrarily many distinct places where
changing one cell on a copy can request a stationary report. A
different selector lets the same change suppress a report forever.
The [fixed cyclic tag scanner](../seven_anchor/README.md) has a
corresponding set of active source instructions in strictly increasing
order. Replacing one appendant has the same effect as changing the
cell.

**These are diagnostic interventions.** Between them Rule 30 runs
normally and the stationary alarm checks sites 0 and 1 for 01 at
every tick, including startup. The ordinary source uses one fixed
cyclic tag program. A diagnostic source copy substitutes the indicated
appendants. The list of interventions comes from outside both runs.

## One change at any later opportunity

Use the three disjoint literal masks of the [eight-state patch](../seven_octo/README.md).
Let N ≥ 11, let i = a+2b+4c, and take D from this table.

| i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| D | 161 | 154 | 175 | 189 | 231 | 168 | 182 | 203 |

Choose any q and any p from false, true, c AND (a=b), and its
complement. The selector is independent of a,b,c. For every n from
0 through N−11, take the same original run and use

```
tick = D + 280 + 70n
site = 15(N−6−n) + 18
```

The ordinary result is q. On a copy, flip just the indicated one
to zero. The resulting answer is p, for every permissible n. Each
positive first report occurs at **106+70N** measured from startup.
Every negative gives perpetual silence. Gates 2 and 4 request and
suppress respectively, in all eight input contexts.

`Rotor.joint` supplies all N−10 source opportunities together.
Every one executes after consumption of the original tape and
before any mark. It is an active phase-42 one. The diagnostic change
uses the phase-27 appendant at that single step, preserving the head
consumption and phase advance. An unmarked negative source continues
forever.

## Reloading the front

The selected one is an ambient background cell. The generated
request is 17 sites to its left, **55 ticks later**. Its first cell
is zero. The next cell is the veto. On the unmodified branch the
veto is one. On the changed branch the veto is zero. The two branches
therefore differ at a newly generated source instruction too.

| Command | Source appendant | Veto | Generated active phase | Next opportunity |
|---|---:|---:|---:|---:|
| Leave alone | 42 | 1 | 390 | 140 ticks later |
| Flip once | 27 | 0 | 375 | 56 ticks later |

The next command site is 30 cells farther left in either case.
Both transitions renew the same 19-prefix invariant with the upper
suffix free. Two ordinary background periods suffice per command.
No additional data patch or precomputed command word is placed at
the next site.

## A list of changes

Choose a target K and a binary list of length M with S ones. Start
at the opportunity indexed by n above. Require N ≥ n+2M+2K+7.
Each command follows the timing in the second table. The row is
chosen using only N, K, the selector and the three literal inputs.
Neither the command list nor n is used to build it.

| Count | Result | First positive tick |
|---|---|---:|
| S < K | q | 190+70N−84K |
| S = K | p | 190+70N−84K |
| S > K | true | D+70N−84S |

Each changed transit saves 84 ticks. The stationary reader distinguishes
the equal and lower counts. An excess reaches the alarm before the
reader begins. Gate 4 consequently reports exactly for S ≠ K. Gate 2
reports exactly for S ≥ K.

`Rotor.paired` proves the complete physical diagnostic and its source
transcript. Each source command, including each unchanged step, has a
later ordinary active instruction carrying the generated veto before
the next command. `Anchor.Mirror.lengthBound` and `Rotor.aligned`
ensure that an appendant replacement rejoins the changed frame within
one binary pass. The following frames can accept more changes.

This leaves open an autonomous supply of independent requests. The
diagnostic results establish consequences of changes at actual
generated instructions and include their subsequent interactions.

## Replay

```sh
python -m research compass_bell_aperture_seven_rotor 0101 --k 2 --gate 4
python -m research compass_bell_aperture_seven_rotor 0100 --k 2 --gate 4
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_rotor.py'
```

The low selector bit enables c AND (a=b), the next inverts the
equal-count value and the high bit selects q. The replay checks
every tick of a finite cone and each generated veto. The tests also
cross-check the single-edit cases with the standard orbit runner.
The imported proofs in `CompassBellApertureSevenRotorOrder.lean`
cover all stated sizes and permanent negative outcomes.
