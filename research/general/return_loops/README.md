# Repeated round trips and a physical NAND

The return register in [ROUND_TRIP.md](../round_trip/README.md) can launch a
new rightward trip as soon as it comes back. The launch combines
a physical control bit with the arriving bit. This gives three
constructions with different guarantees.

| Initial program | Tails | Result |
|---|---|---|
| A finite nonempty cycle | Fixed for the chosen cycle | Repeated trips forever, with a readable bit at the same site after every instruction |
| An arbitrary infinite schedule | The left side encodes the schedule | A single orbit may carry the bit arbitrarily far away and back |
| A finite list ending in a receiver | Fixed period 816 on the left and zero on the right | The stationary detector gives the final result, with no earlier hits |

## Gate and motion

Take the instruction boundary as time zero and site zero as the
origin. The arriving bit b is at site 1. The available instructions
have a natural parameter r controlling excursion distance.

* A hold takes 179+70r ticks, returns b to site 1 and prepares for
  the next instruction.
* A test takes 177+70r ticks. For a test, the three sites −3, −2, −1
  encode an unsigned number s in low-to-high order. The returned
  bit is the NAND of b and the predicate s = 1.
  In particular, when the higher two cells are zero the answer
  is the NAND of the actual bits at −3 and 1.

`Rule30.Reflect.physical_nand` proves this equation on every iteration
of a cyclic program. `Reflect.single` shows that switching a test
between s = 0 and s = 1, with its continuation fixed, changes only
site −3 of the left controller at that instruction boundary.

The launch takes 9 ticks for hold and 7 for test. The origin then
moves 15+6r sites to the right at one site per ten ticks. It reverses
in 20 ticks, shifting eight sites left, and the remaining r return
steps each take ten ticks and move six sites left. The launch itself
shifts seven sites left, so the total displacement is zero. The
physical bits along both directions are given by `Reflect.outbound`
and `Reflect.inbound`.

## Infinite operation

For the cyclic layout, only initial site 11 changes with the input b.
After 20 ticks it is loaded at site 1. For any nonempty command cycle,
`Reflect.forever` and `Reflect.checkpoint` prove every cycle and every
intermediate result. The left controller is the fixed stream of a
finite machine, with a one-symbol delay ensuring that the fixed stream
is well-defined. A separate finite machine accounts for the initial
turn. `Reflect.has_encoding` gives a finite patch with fixed tails
for each cycle, including a bound on the sum of preperiod and period.
The finite machine constructs initial data only. The orbit runs on
Rule 30 alone.

`Reflect.Stream.ever_farther` gives another layout with hold radii
0, 1, 2, … on one infinite row. Let t₀ = 20 and let
tₙ₊₁ = tₙ + 179 + 70n. The same input bit is at site 1 at time tₙ,
at site 6n+1 at time tₙ+179+60n and back at site 1 at tₙ₊₁.
Each starting cell is given by a finite computation from the schedule.
No ultimately periodic left tail is claimed for this increasing
schedule.

## Four ordinary input cells and a fixed alarm

`RawLaunch.computes` checks a separate launch with four raw inputs.
Relative to an origin j, only sites j+15 through j+18 vary. Their
conjunction enters a right-moving register after ten ticks. After
the reflection their four-input NAND is at j+1 at tick 30.
`RawLaunch.independent` checks the common surrounding cells.
The prefix check allows all sites after j+23 to be arbitrary.

`ReflectAlarm.accepts` feeds this result through any finite command
list and into the stationary detector at sites −14 through 1, word
1100110000101011. If h is 30 plus the total command duration, a
receiver of 3h+19 return steps puts the first hit at 31h+190, with
period 17 thereafter, exactly when the answer is true. Otherwise
there are no hits. The empty command list gives NAND and a single
test with control 1 gives conjunction. The receiver and the command
timing are independent of the four inputs.

## Replay

```
python3 -m research reflect_loop hold 1/2 0/3 1 --repeat 3
python3 -m research reflect_loop --raw 7
python3 -m research reflect_loop --raw 15
python3 -m research reflect_loop 1 --raw 15
```

A command is `hold` or a three-bit field given in decimal, optionally
followed by a slash and a radius. With `--raw` the input integer
selects the four-bit field and a finite run ending at the detector.
The examples give a first NAND hit at tick 1120 for input 7, no NAND
hit for 15, and a first conjunction hit at 6607 for 15.

The program specifies which trip is taken next and how far it goes.
Data changes the register and the detector answer. Deciding the
schedule from an evolving unbounded tape remains open.
