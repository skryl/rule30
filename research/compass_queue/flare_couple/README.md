# A physical register and a moving Queue on one row

The [three-state switch](../../forward_loom/switch/README.md) allows an arbitrary
upper suffix. Place the moving raw-table Queue there, preserving the
entire upper ray from its tap at precision 3n+3. This includes every
record in the n-bit initial tape and the first empty record. The
lower switch receives its own commands.

`Couple.encoded` supplies a finite patch with a fixed period-143 left
tail and a blank right tail. `Couple.initialTape` tests the original
tape on the initial row using only the program's reference clock,
the register cut, the length n and a proposed word of length at most
n. `Couple.kept` and `pins` preserve the complete moving history of
the upper interval. All deeper taps still exist by the dyadic
displacement argument on the unchanged periodic left tail.

## Two encodings for the growing four-phase program

Both use the [one-command-per-bit test](../flare_growth_switch/README.md)
for the program (101010,0100,ε,ε), marking a one at phase 3. Both
are defined on every finite binary input. The literal 0011 on sites
−2 through 1 is tested at every tick.

* `Growth.Orbit.code` starts data commands immediately. The Queue
  begins at site 18+10868n and its reference geometry depends only on
  length. The first positive alarm is at 21736n+16. A marked Queue
  launch can come much later. `Orbit.answer` proves equivalence with
  the raw moving reader on this same row.
* `Growth.Delay.scheme.code` places identity commands before the n data
  commands. The delay depends only on n. Every actual first marked
  launch is earlier than the first data command and hence earlier than
  the stationary alarm. `Delay.chronological` gives the literal
  bounds and an exact Queue parse at this launch.
  `Delay.scheme.simulation` and `initRel` give a positive-duration
  source-step simulation on every input. The unmarked absorbing
  empty state is silent forever. Every nonempty transition uses the
  moving Queue's ordinary elapsed time, and `Delay.moving` certifies
  the unique raw-reader duration.

The two mechanisms share one Rule 30 orbit. The register's commands
encode the initial input independently. The moving Queue does not
send its mark to this register. The all-input simulation here uses
a special language theorem for one growing cyclic program.

## The length-only bound

After the first n steps at most n packets remain. Rotating up to the
first B takes at most one pass and leaves at most 2n packets. Each
silent anchored generation forces another power of two to divide the
initial A count. The binary logarithm of 2n plus one therefore suffices.
`Growth.Classify.firstBy` bounds every first source mark strictly below

    K = n + 6 + 48 n².

This conservative bound allows six steps per packet and a doubling of
the packet count per generation. The tape after i steps has length at
most n+6i. Its launch rank is bounded above by 2^(3i+3(n+6i)).
The raw period is 1024. The delayed construction uses

    M = 1024 · 2^(3n+21K)

identity commands. At tick 312M the two register indicators still show
its initial value by `Scheme.neutralAt`. The first positive 0011 is at
21736(M+n)+16. Negative inputs have no hit at any tick. These very long
orbits are proved in Lean. The short AVX replays in the switch notes use
the unpadded detector with a blank upper suffix.

## Reuse

`Couple.Scheme` takes a target, a list of three-state transformations
for each input, a fixed initial register, an exact language proof
and a length-only mark bound. `Scheme.simulation` supplies the generic
positive-duration result. Its assumptions alone do not restrict
the work of the command encoder. In this instantiation the data
command at each position is selected by one bit, position and length.

The generic Lean files are `CompassQueueFlareCouple` and its
`Clock`, `Code`, `Test`, `Bound`, `Delay` and `Run` extensions.
The case study uses `CompassQueueFlareGrowth` with the additional
suffixes `Orbit`, `Window`, `Fuel`, `Bound` and `Delay`.
