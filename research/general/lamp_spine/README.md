# Follow a new write on every pass

There is an infinite path of dependent, changing bits in the
[eight-tick register](../../quick/clock/README.md). It stays inside
sites 1 through 9. At each low return it reaches the register at site
1. On the very next pass it goes back into the data. The same path
visits **every subsequent hit** of one stationary detector.

A link in the path has a precise experimental meaning. Let its source
be site A at tick t and its destination be site B at tick t+8.

* On the original orbit, B changes at least once between ticks t+1
  and t+8. Take its last change in that interval.
* On a copy at tick t, reverse only A and run eight ticks. The new B
  now has its earlier value, the one immediately before that change.
  This comparison also enters a legal clock state with both register
  copies high.
* The B of this link is the A of the next one. Its own single-cell
  comparison starts from the original row at t+8.

The computation itself runs without changes. Selecting the path
requires one current site number and a fixed function of the current
19 positive cells. Nothing is supplied to the automaton by this
selection. The [Lean result](../../../Rule30/LampSpineResult.lean)
applies to every legal starting word, including an empty payload.

## A run with two initial ones

Start with ones at sites 1 and 2 and zeros everywhere farther east.
On the west use the ordinary clock. The first literal hit is at 16.
Start at its low register eight ticks later.

| Start | A | B | Last change of B | Value at end | Literal at start |
| ---: | ---: | ---: | ---: | ---: | --- |
| 24 | 1 | 4 | 26 | 1 | |
| 32 | 4 | 8 | 40 | 1 | |
| 40 | 8 | 7 | 48 | 0 | |
| 48 | 7 | 5 | 56 | 1 | |
| 56 | 5 | 1 | 63 | 0 | yes |
| 64 | 1 | 5 | 71 | 1 | |
| 72 | 5 | 1 | 79 | 0 | yes |
| 80 | 1 | 3 | 88 | 1 | |
| 88 | 3 | 4 | 93 | 0 | |
| 96 | 4 | 4 | 104 | 1 | |
| 104 | 4 | 5 | 112 | 1 | |
| 112 | 5 | 1 | 119 | 0 | yes |

Look at the hit at 56. Reversing site 7 at 48 changes the new bit at
site 5 and suppresses the literal at 56. The clock still shows the high
gate at 55 and begins the instruction at 57. Alternatively, leave the
earlier pass intact and reverse only site 5 at 56. Both experiments
change the low gate at 63 to high. The next instruction after 57 starts
at 65 in either comparison, instead of 73 on the actual run.

This two-pass dependence holds at every subsequent hit. The earlier
write changes the intermediate data site **and** the later register in
a single experiment. The proof also connects this case to the
[physical XOR](../lamp_rail/README.md) that generated the decision.

A change made just once may have different effects farther along the
path. In this example a single reversal at site 1 at tick 24 changes
the destinations of the first five links. At 72 the sixth destination
agrees again, even though repeating the comparison from the original
row at 64 changes it. The infinite theorem certifies each dependence
on its own actual row. It gives no infinite sensitivity to one initial
perturbation or access to arbitrarily distant storage.

## Reading from a late start

At every tick test for `10111111011101010111001` on sites −17 through 5.
This fixed literal always arrives within the next 1,208 ticks on a
ready clock. Wait eight more ticks and start the path at site 1.
Restarting after any later literal gives exactly the remaining suffix
of the same path. After the start, the path reaches site 1 precisely
eight ticks after a hit. Every other site it visits lies in 3 through 9.

On the [remote encoding](../lamp_relay/README.md), the same detector
is silent forever for a false result. A true result gives these paths
indefinitely. From any tick `r` the first available hit is earlier
than `max(r, 4263 + 70 n) + 1208`, with n the distance parameter.
The stationary test itself needs no site number or clock reading.
The additional path identifies how the changing data is used.

## Why the path cannot end

Each eleven-bit prefix has a mask of possible sender sites. If the
register is low, only site 1 is allowed. At a literal, only data sites
3, 4 and 5 are allowed. Otherwise sites 3 through 9 are candidates,
subject to a high gate on the comparison.

For every permitted sender and **every** eastern continuation, take
the intersection of three sets on the next boundary.

1. Sites allowed to send at that new prefix.
2. Sites where the eight-tick comparison differs from the real row.
3. Sites whose new value differs from a value on at least one of the
   seven intermediate rows of the real run.

The intersection is nonempty. The rightmost site in it is the
destination. This gives a deterministic choice rule that can be
applied again. The eleven-bit address needs at most eight further
cells to compute both successor prefixes, which explains the
nineteen-cell reading.

The finite certificate has 538 allowed senders at 335 nonempty
addresses. The [checker](../../../Rule30/LampSpineTable.lean) can stop
reading further bits as soon as both cones have enough guaranteed
output cells. The [prefix proof](../../../Rule30/LampSpinePrefix.lean)
justifies this shortcut for all suffixes. The [physical proof](../../../Rule30/LampSpineWire.lean)
checks the special case of reversing the low register at just one of
its two copies. The [link](../../../Rule30/LampSpineLink.lean) and
[path](../../../Rule30/LampSpinePath.lean) give the individual effects
and their indefinite continuation.

## Reproduce

```sh
python -m research.general.lamp_spine.lamp_spine
python -m research.general.lamp_spine.lamp_spine --join 57
python -m research.general.lamp_spine.lamp_spine --remote 0 6 1 0
python -m research.general.lamp_spine.spine_table --generate
python -m unittest tests.python.general.test_lamp_spine
lake build Rule30.LampSpineResult
```

The replay observes every ordinary tick. The diagnostic copies use
full light cones around the original physical rows. The Python table
checker tries all 256 eight-cell continuations separately, including
those covered together in the Lean certificate. The generation option
reconstructs the masks from Rule 30, discarding dead ends and then
removing redundant choices.
