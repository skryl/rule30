# A returning command and a fixed alarm

Import [PentaTollExchange](../../../Rule30/PentaTollExchange.lean),
[PentaTollSimulation](../../../Rule30/PentaTollSimulation.lean) and
[PentaTollDevice](../../../Rule30/PentaTollDevice.lean). Names below are in
`Rule30.Penta.Toll`.

**One ordinary Rule 30 orbit, with no observation horizon.** Every
69,537 ticks the current [Chime](../../penta/splice_chime/README.md) register comes
back to the same eight sites. The alarm sees the result of each new
test. A failed test regenerates the next complementary pair. After
exhaustion the same alarm repeats forever. A nonhalting run never
matches the alarm at any tick.

Chime is a restricted cyclic tag family. There is only one live bit
between tests. Its genuine queue alternates between at most three
symbols and the empty tape, and the two possible live pairs at the
start of each table period give a finite decision bound. This result
does not cover general Penta programs or unbounded queue memory.
The [Signal](../../penta/splice_signal/README.md) receiver can decide the same
source in a bounded number of tests. Here the physical computation
itself continues, even through infinitely many unsuccessful offers.

## A late switch

`Wait.late` gives one table per n. The two inputs differ only at
site 7. Perform 2n complements followed by one test of the fresh bit,
and repeat. Each complement really removes both current heads and
appends their complements via the active rule of the tag pair.
For input one the first match starts at tick 139,074n + 11,235,
then repeats every 69,537 ticks. Input zero gives silence forever.

At tick 139,074n + 143 site −64 holds the newly generated bit. A
diagnostic flip of just this cell exchanges *all* positive and negative
answers of the two orbits. Earlier rows stay exactly as they were.
The same program and the same west tape are used in both directions.
The ordinary result requires no flip. The period of the source table
grows with n in this family. For the single table 10 and initial bit
zero one can also intervene at any turn after any number of misses.

## The recurrent construction

A program is a sequence of slots. Each slot's protected western load
occupies 14,912 cells. It transforms the returning five-state packet
at sites 0 through 7, in 10,205 ticks with a displacement of −4,707.
`PentaTollDoors` proves conversion in both directions between these
packets and five [Holly](../../hidden_tile/holly_home/README.md) labels. An exit
consumes 22 + 4·19 cells. The corresponding entry consumes 2·19.
The flight uses Holly's 5,752-step lane and recovers the pending
program. Every state is restored to the original sites. Thus the
first 69,537 western bits per slot suffice, including exit and flight.

For a general [five-state device](../../two/five_maps/README.md), 779 ordinary
turns plus three compensating pairs of lengths 18 and 19 fit a slot.
The three pairs together act as identity. `Toll.reports` proves the
result of every device in any sequence on all five inputs. Each new
state 2 gets a report, including after earlier reports.

For Chime the specialized slot contains two maps of ten turns each,
a five-turn command splice that saves three cells, and 760 ordinary
turns implementing identity. The table period consists of mode and
operand pairs (p,b), with any four-entry truth table T. On data d,
the generated bit is c = b OR d. The active tag rule appends nothing
if T(p,c) holds. Otherwise it appends (e,¬e), with e = c if p and
e = ¬c otherwise. The physical update uses the actual generated
command, checked in [PentaTollAction](../../../Rule30/PentaTollAction.lean)
and [PentaTollEdit](../../../Rule30/PentaTollEdit.lean).

| Tick within turn | Site | Observation |
|---:|---:|---|
| 0 | 7 | First live head d |
| 1 | 6 | Second live head ¬d |
| 130 | −61 | Operand b |
| 143 | −64 | Generated command bit c |
| 195 | −82 | Copy of c on the recovered packet |
| 10,270 | −4,740 | First site of the new Holly packet |
| 11,235 | −23,669 | Start of the simultaneous 18,447-cell alarm |
| 11,561 | −5,590 | A low exactly on a marked turn |
| 69,537 | 0 | First site of the next five-state packet |

`Source.compiled` gives the exact relation of both detectors to tape
exhaustion and to the heads on every live turn. `Source.simulation`
and `Source.initialized` give a stepwise simulation for the spatial
plate. The first source step takes one tick. The second takes 11,234
ticks on exhaustion and 69,536 ticks otherwise. The plate fires on
the very row representing a halted state, with every intervening
tick certified quiet. `Fork.tested` proves
the ordinary post-test state and the effect of the diagnostic flip.
At any live turn i and choice c, the edited orbit is checked against
the very same cyclic tag table from the prescribed post-test state.
`Fork.reports` matches every new turn j with step 2j of this
continuation, including j = 0. No spare copies or last operation are
chosen. A diagnostic intervention is distinct from ordinary evolution.

## Detecting without a turn counter

`Ready.spatial` tests the fixed simultaneous pattern on *every* row.
`Ready.vertical` gives an equivalent 18,080-tick word at site −5,590.
`Screen.taps` reduces it to **39 samples of that one site**. For a
candidate start t compare offsets 319 through 326 with the target
word and require a one at all 31 offsets 31 + 570j + extra(j) from
[PentaTollSparse](../../../Rule30/PentaTollSparse.lean). The last offset is
17,132. The complete match becomes known that many ticks after t.

Holly's synchronization test rules out starts within the long
harmonic segment, except the correct marked phase. For any start
between 101 and 17,745 ticks before a launch's alarm time, at least
one required high lands in a certified blank interval 60 through
640 ticks before that time. For a smaller positive lead, the initial
eight tests would have to match an ordinary harmonic fragment, which
is impossible. This covers the entire gap, including the beginning
of the orbit. No launch dates need to be supplied to either detector.

## Input and replay

`supply` is the compatible limit of finite loaders for an arbitrary
prescribed slot stream. It does not inspect the evolving state.
An arbitrary stream can require infinite information. For every
periodic Chime table the stronger `Source.built` gives a single finite
encoding with ultimately periodic west and blank east, shared by both
input bits. For period r the data and left period together use at most
69,537r + 8 + 2^(139,074r) bits. This is an existence and computability
bound. Direct computation of the period can be impractical.

```sh
lake build Rule30.PentaTollExchange Rule30.PentaTollDevice Rule30.PentaTollSimulation
make preload_fast orbit_fast
python3 -B -m unittest discover -s tests -p test_penta_toll.py -v
python3 -B -m research penta_toll 1 3 00 00 10
python3 -B -m research penta_toll 0 3 00 00 10 --edit 2
```

The replay computes the required finite western prefix, samples a
single uninterrupted cone and checks every available temporal window,
both full and sparse. It checks the simultaneous pattern at the predicted
launch offsets and the source heads and generated command bits directly.
Both commands above give first exhaustion after six tag steps and the
first alarm at tick 150,309. The infinite exclusion and recurrence
claims are Lean theorems.
