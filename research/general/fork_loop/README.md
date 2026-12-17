# A computed bit selects the direction of a Rule 30 register

Put four bits at sites 15 through 18. Rule 30 computes their NAND
at site 1. Fourteen ticks later that bit determines which register
is present. On a zero there is an incoming register at −7 and it
moves six sites left. On a one there is an outgoing register at 1
and it moves one site right. Both motions take ten ticks.

At the end of those ten ticks a common incoming register at −13
holds the complement of the selector, with the entire next controller
in place. On a one this happens at the same time as the outgoing
state at 2. Thus the branch leaves a usable answer on the left in
both cases. The construction can repeat forever from one initial
row between fixed periodic tails.

## Four decisions

Run `python3 -m research fork_loop --value 15` and repeat with `--value 14`.
The only changed initial site is 15. There are no later inputs.

| Branch tick | Input 1111 | Input 1110 |
| ---: | --- | --- |
| 44 | Left | Right |
| 377 | Right | Left |
| 710 | Left | Right |
| 1043 | Right | Left |

The first selection is the NAND of the four physical inputs. This
example complements the selector on every pass. An optional finite
list of [gate commands](../return_loops/README.md) can compute a new selector
on each visit. The pass duration is fixed by the commands and the
radius. A second example is `python3 -m research fork_loop 1/2 --radius 1`.
With no `--value`, the script checks all sixteen inputs.

## What a branch does

Let t be the tick of the decision, with b the bit at site 1. With
no preceding gate commands the first t is 30. The table gives exact
sites and times for the two possible values of b.

| Observation | b = 0 | b = 1 |
| --- | --- | --- |
| Word at −6 through 5 at t+14, low bit at −6 | 3671 | 3526 |
| Incoming true state at −7 at t+14 | Yes | No |
| Outgoing false state at 1 at t+14 | No | Yes |
| Data path over the next ten ticks | −7 to −13 | 1 to 2 |
| Common incoming data at −12 at t+24 | 1 | 0 |

The two state tests in the table are the same `ReturnMemory.In`
and `ReturnMemory.Out` conditions that implement [round trips](../round_trip/README.md).
They are accompanied by the corresponding control words. Selection
uses the same left controller in both cases. The right branch includes
a sample at site 2 at t+16 and a full outgoing window at 2 at t+24.

After the choice, the complemented bit controls the next excursion.
Choose any radius r. At t+33 the outgoing register starts at −20 with
bit b. For each 0 ≤ i < 28+6r, site −19+i reads b at t+35+10i.
At t+333+70r the complement of b is back at site 1, ready for the
next gate list and branch. These are ordinary Rule 30 updates.
The two branches share the same timetable. There is no unbounded
memory or simulated tag machine here.

## How the program fits together

* `Rule30.ForkPlan` combines single control ticks with shifts of the
  data window and proves that a finite inverse control word can be
  recognized from its initial bits.
* `Rule30.ForkSelector` checks the fourteen-tick selector. Its seven
  shifts consume known cells of the controller. The right pattern has
  the first ten bits of the positive-speed launch code. The ordinary
  return instruction also works for this pattern, so the positive
  branch and the updated incoming register coexist. `Mid.out_iff`,
  `Mid.path`, `Mid.payload`, `Mid.positive` and `resume` give the
  interface and leave an arbitrary continuation tape.
* `Rule30.ForkLoop` feeds the computed bit back. `physical` relates
  the first outgoing state directly to the raw NAND inputs. `routes`
  and `updated` cover every subsequent decision and excursion.
* `Rule30.ForkEncoding` gives the finite-patch encoding for each gate
  list and radius. A finite-state machine with delayed output computes
  the initial left half-line and bounds its preperiod plus period.
  This bound can be large. The right tail is zero.

Import `Rule30.ForkEncoding` for these results in namespace `Rule30.Fork`.
