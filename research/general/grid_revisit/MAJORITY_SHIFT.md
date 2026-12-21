# Two stationary receivers on one weighted orbit

Pairing the 48-tick pulses and moving the contact by one tick changes
the [oscillator](MAJORITY_SCAN.md). The first failed transition now
starts a serial arithmetic program. Its result controls a fixed
193-cell detector, with a Lean equivalence at **every ordinary tick**.
The end of the same pulse train retains the entire weighted count up
to any chosen precision. A second, later oscillator failure switches
a read at another stationary site.

The two events have different roles. The first tests positivity. The
later failure identifies a valuation and controls a fixed-site gate.
Its readout still uses a schedule. There is no identified route from
the later failure to the first detector.

A [moving operand scan](MAJORITY_WORD.md) extends the first track.
A failed transition at any digit can reach the fixed detector, with
the first mismatch tracked back to a specific initial site.

## Row and first contact

Choose natural weights, one raw input pin per weight, a positive
corridor length `r` and a finite program. The initial configuration
has the fixed alternating background on the west and blank on the
east. Every other cell is independent of the input bits. Let `n` be
the number of weights, `S` their sum, and `N` the resulting weighted
sum. The first contact occurs at

```text
T = 1543 + 360 n + 768 S.
```

A pair observed at sites `p+2,p+3` at contact moves one site west per
tick. The event called a break is a change away from the ordinary
transition `00 → 01`, `01 → 00`, `10 → 00` or `11 → 00`. At time
`T+1` the actual new pair at `p+1,p+2` is `11` if `N>0`, otherwise
`00`. The western operand stream is the same in both cases. After
another `u` ticks, for `1 ≤ u ≤ r`, the pair is

```text
0, [N > 0] XOR (u mod 2).
```

The phase persists for any selected corridor length. At its end the
recorded instructions run in order. Each instruction can apply one
of the sixteen binary Boolean functions with an independent literal,
or subtract the current bit from a little-endian word and return
the borrow as the next bit. The difference bits are written by Rule
30 and the final bit drives the detector.

For every time `t` the fixed detector fires precisely if the program
returns one and `t` equals a date depending only on the weights,
corridor and program. For empty program and even `r` this is a test
of the first break. Restoring either the pre-transition side cell
or the pair just emitted suppresses that alarm. Replacing the emitted
pair by `c,d` starts the phase with `c OR d`. Changing only the eastern
cell of any later beat reverses the phase sent to the program. These
interventions test the actual signal. The ordinary execution needs none
of them.

## The second receiver

Every contact `j` at `T+96j`, for `0 ≤ j ≤ N`, tests `j<N`. At
`j=N` the pair begins with a normal transition. Its subsequent
behavior depends on a memory driven by the 96-tick word repeated
`N` times. The leading `2r` memory bits started blank at first
contact. Their evolution through the end of the train is independent
of the program beyond that prefix. The moving writes at the first
`k` dyadic pins agree on two such boards exactly when the counts agree
modulo `2^k`, provided the next pin still fits.

Take `r=96(S+1)`. For `N=2^k(2m+1)` let `j` be the first changed
pin after `2^k` periods. The universal bound `j ≤ 192·2^k−1` leaves
room for three more cells on this same board. The first failed
transition on the later sweep occurs at age `floor(j/2)+2` from
terminal contact. The failed bit controls the [triple arithmetic](MAJORITY_TRIPLE.md).
Restoring just that bit reverses the next eastern selector and the
result two ticks later at the same site.

The [stationary gate](MAJORITY_STATIONARY.md) also applies. At the
eastern end of the installed row the first possible difference from
this repair occurs at tick

```text
U = 2238 + 534 n + 1216 S + j.
```

The following tick selects the one- or two-tick instruction, and
the higher memory bit at `j+3` affects the selected result precisely
for the two-tick choice. The arrival times for all candidate digits
can be fixed before setting the input pins. The value at arrival
can be masked by other generated data. Only the first receiver has
an all-time alarm theorem.

## Native replays

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_shift 1 000 6:1 0000 --weights 1
python -m research.general.grid_revisit.grid_revisit_majority_shift 1 --weights 1 --scan
python -m research.general.grid_revisit.grid_revisit_majority_shift 1 --weights 1 --scan --repair
python -m research.general.grid_revisit.grid_revisit_majority_dual 1
```

With `r=8`, the one-weight example fires at tick 214659. The repair
has no match through 214660. With `r=192` the actual later failure
is at time 2769 and site 33586. At site 34805 the ordinary read at
time 3989 selects one tick. The repaired read selects two. On this
same unedited run the stationary detector matches at tick 228647.

## Lean

The namespace is `Rule30.Grid.Revisit.Majority.Higher.Shift`.

* [Clock](../../../Rule30/GridRevisitMajorityHigherShift.lean)
  and [board](../../../Rule30/GridRevisitMajorityHigherShiftBoard.lean)
  prove the pulse train, raw input positions and all contacts.
* [Track](../../../Rule30/GridRevisitMajorityHigherShiftTrack.lean),
  [motion](../../../Rule30/GridRevisitMajorityHigherShiftMotion.lean),
  [reset](../../../Rule30/GridRevisitMajorityHigherShiftReset.lean)
  and [phase](../../../Rule30/GridRevisitMajorityHigherShiftPhase.lean)
  prove the actual oscillator and transfer to the program.
* [Dock](../../../Rule30/GridRevisitMajorityHigherShiftDock.lean)
  and [interventions](../../../Rule30/GridRevisitMajorityHigherShiftIntervene.lean)
  give `Receiver.alarm`, `stationary`, `arithmetic`, `replacePair` and
  `intervene`.
* [Sweep](../../../Rule30/GridRevisitMajorityHigherShiftSweep.lean),
  [same orbit](../../../Rule30/GridRevisitMajorityHigherShiftOrbit.lean)
  and [station](../../../Rule30/GridRevisitMajorityHigherShiftStation.lean)
  prove `Orbit.orbit`, `restore`, `compare`, `arrived` and `both`.
