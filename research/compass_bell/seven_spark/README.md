# A dormant row and a literal one-cell trigger

Keep [Harbor](../seven_harbor/README.md)'s detector `001011`
enabled at sites −2 through 3 at all ticks. There are two rows
differing in **exactly one cell**, at site 0. With that bit zero
the detector never fires. With that bit one the detector fires
exactly at times `17 + 30*k`.

The namespace is `Rule30.Watched.Control.Seven.Edge.Spark`.
`code` is a single fixed-length encoding. Its 157 written cells
start at −4. The western period has 2,145 cells and the eastern
tail is blank. The first input bit, defaulting to zero, is
written literally at site 0. The other 156 cells and both
periodic tails are independent of it. See `site`, `elsewhere`,
`encoded`, `exactTimes` and `decision`.

## Why one bit works

Start Harbor with its first state true, evolve three ticks, and
translate the row 143 cells to the east. The original detector
then looks at the periodic part of the stationary rail. `absent`
checks all fifteen phases there. `support` proves the rail persists
even as the eastern word changes. This gives `forever`.

At that translation the rail's phase-3 western values agree with
the phase-11 Harbor preparation at every negative site. The only
discrepancy on the nonpositive half is at zero. Setting that cell
to one exposes Harbor's phase 11 and the required eastern prefix.
Four ticks later the machine is ready with its control bit true.
The kernel checks silence on the way and all subsequent report
times.

## A later intervention

`switch` gives the same dichotomy at **every** time `15*n` of
the silent run. Leave the row alone and it remains silent. Flip
site 0 then resume ordinary evolution and reports come exactly
17 ticks later and every 30 ticks after that. The time of this
later flip is an external diagnostic choice. The two cases in
`decision` use just the initial bit and have no later edits.

This is a physical switch for a single Boolean input. It gives no
general CTS simulation or nontrivial input-language reduction.

```sh
python3 -m research compass_bell_aperture_seven_spark 0
python3 -m research compass_bell_aperture_seven_spark 1
python3 -m research compass_bell_aperture_seven_spark 0 --edit 75
```
