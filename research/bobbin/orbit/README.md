# A returning head, a growing queue and an alarm

Two prepared Rule 30 rows with the same periodic exteriors differ
only at site 2571. One runs forever. The other gives its first
stationary report at tick 76,027 and repeats it every 69,537 ticks.
Both use the [same repeating head instruction](../../hidden_tile/holly_four_station/README.md)
throughout. On the live orbit the contact at 2571 is reloaded from
a previously written slot.

[The main results](../../../Rule30/BobbinOrbitResult.lean) connect
these rows to the original five cyclic tag rules
`10000, 00100, 01000, 0, 00110`. They include a passive readout of
the **whole live queue at every sweep boundary**, a direct read of
the active block at five fixed sites, and an all-tick alarm proof.

## The two branches

Write X = `01000`, P = `10000`, Z = `00110`, Y = `00100` and
H = `01001`. The two ordinary source tapes are `0000 X` and
`0000 H`, without spaces. Four lows bring the cursor to phase 4.
A sweep then consumes the current word exactly once, saving its
appendants for the next sweep.

| Input to the sweep | Next queue |
| --- | --- |
| Yʳ X | Yʳ P |
| Yʳ P | Yʳ Z |
| Yʳ Z | Yʳ⁺¹ X |
| Yʳ H | Yʳ P 0 |

On the first branch the population grows by one record every three
sweeps. Every old Y is read and replaced before the last active bit
is tested. On the second branch the high at the end of H appends a
singleton zero at phase 3. [The phase change](../../../Rule30/BobbinOrbitFlush.lean)
drains **any** population. The subsequent queues are Yʳ Z,
Xʳ⁺¹ 0, Yʳ⁺¹, a string of r + 1 zeros and the empty tape. The exact
cost from Yʳ H through exhaustion is 26(r + 1) + 2 commands.
The ordinary H input first empties at command 32.

## What is physically present

Use tick 0 for the initial contact and add 69,537 per turn.

| Local tick | Absolute sites, in reading order | Meaning |
| --- | --- | --- |
| 0 | 2559, 2560, 2564, 2565, 2571 | X or H at a decision |
| 301 | 2438, 2427, 2424, 2423, 2437 | Current active block |
| 305 | 2426 through 2430 | The five adjacent cells spell Y exactly on Z turns of the live run |
| 1404 | 1918 | Inverted representation of the newly admitted bit |

[The physical gates](../../../Rule30/BobbinOrbitControl.lean) include
two causal checks. Clearing the first high of Z destroys the center of
the Y produced four ticks later. At any X turn, setting only the contact
to one changes the displayed X to H, reverses the newly admitted bit,
and starts the same delayed alarm. All changes are tests on separate
copies. No interventions occur on either ordinary run.

The live controller at turn `3(k+2)` reads the admission from turn
`3k+2`. The physical alarm is a single fixed word on sites −18,929
through −483, observed at every tick.

## Reading a growing population

At tick `69537k + 301` from the initial contact, the easternmost high is
at `64322 + 69537k`. Its position determines the number of available
record slots. The record for earlier turn i begins at
`2426 + 69537(k−i) − 4`. The [readout](../../../Rule30/BobbinOrbitArchive.lean)
uses a reversible triangular map on the **current suffix** from that
position through the easternmost high. It undoes the moving-frame
mixing to recover the five sites emitted on turn i. No stored rows,
initial input or previously decoded queue are arguments. Keep every
Y and concatenate the active block. The result is exactly the source
FIFO at the start of sweep k. Changing a central storage bit in a
diagnostic row [changes its logical record](../../../Rule30/BobbinOrbitRead.lean)
while preserving older records and the active block.

There is also a [direct observation](../../../Rule30/BobbinOrbitReturn.lean)
without the inverse map. For any requested number of records, some
arbitrarily late contacts display that many disjoint, literal
`00100` words in initially blank space. Each is the return of a
different emitted Y. The proof uses the periods of nested finite
leading blocks. These simultaneous literal records form a sparse
subset of the queue.

## What still prevents feedback

The live width grows on one fixed input, but every accumulated Y is
a copy of the same word. At a contact, even replacing the **whole
half-line east of site 5535** leaves every future active block,
emission and alarm unchanged. The
[isolation proof](../../../Rule30/BobbinOrbitLimit.lean) applies to
either contact setting. The returning four-slot controller can make
a new choice at the same site. Its ordinary live itinerary repeats,
and the remote population cannot independently change it.

The complete readout is for live sweep boundaries. The stationary
alarm works on both ordinary inputs and the one-contact tests. This
does not give a physical trace of every intervening FIFO command,
a complete readout of all draining sweeps, or a universal compiler.

## Reproduce from the repository root

```sh
lake build Rule30.BobbinOrbitResult
make orbit_fast preload_fast
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_orbit.py' -v
python3 -m research.bobbin.orbit.bobbin_orbit
python3 -m research.bobbin.orbit.bobbin_orbit --rounds 6 --stop 3
```

The [replay](bobbin_orbit.py) evolves a finite Rule 30 cone from
before the initial contact. Its native backends accelerate the row
updates and inverse readout. The first run decodes Y X in turn 3.
The second changes just that turn's contact, decodes Y H and sees the
first report at tick 284,638. Use `--stop 0` to select the ordinary H
input at initialization. Python samples the scheduled alarm windows.
Lean excludes every other tick and covers all future turns.
