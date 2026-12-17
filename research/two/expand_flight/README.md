# Rule 30 transport at all three expansion rates

The [growing counter](../expand/README.md) uses gains 2, 3/2 and 5/3.
For any one chosen update and positive starting magnitude N, a
programmed Rule 30 excursion carries one literal bit to site 1 at
tick **702 times the new magnitude**. At that instant the register
and an arbitrary supplied continuation are ready to use again.

The path is selected at installation. Each of the three paths
works on its own for **either** data bit. A running controller
that chooses the path from a divisibility test is still needed.

## Timing

The [rightward register](../../general/right_memory/README.md) moves one site every
ten ticks. Take L = 78N. At a delay of ten ticks per site it
reaches site L in 780N ticks. A unit-speed ray leaving the origin
at tick 702N reaches that same site at that time. This is the
kinematic intersection for a one-tenth-speed mirror. The actual
turn here is programmed in the western tape.

| Gain | Net speed west | Block width | Block time | Return date |
| --- | --- | ---: | ---: | ---: |
| 2 | 1/8 | 78 | 624 | 1404N |
| 3/2 | 2/7 | 78 | 273 | 1053N |
| 5/3 | 1/5 | 78 | 390 | 1170N |

The first block includes a turn taking 20 ticks and moving eight
sites west. The other N−1 blocks all have the same program for
a given speed. The bit is observable at each return boundary.
Before the turn, site i+1 at tick 10i+2 contains the complement
of the input for i from zero through L−1. On the return, at tick
780N + j times the block time, site 78(N−j)+1 contains the original
bit for j from one through N. These statements cover the same
orbit. One run in each pair of tests also uses random material
east of site 13.

[Road.block](../../../Rule30/TwoExpandSpeed.lean) checks all six paths.
[Road.update](../../../Rule30/TwoExpandFlight.lean) ties the chosen path to
a legal expanding order. Lean uses n = N−1 for the remaining
block count. The three paths use compositions of the [gate and
reflection](../../general/return_loops/README.md), ten-tick glides and fourteen-tick
inverting hops. Each gate can be followed by any number of
rightward steps before bending back.

## Installation and detector

Only site 3 changes with the bit. With the standard destination,
the [finite encoder](../../../Rule30/TwoExpandTail.lean) uses a common
period-816 western tail, a blank eastern tail and a finite patch
of 309 + 144T cells, where T is the return date. The 16-site word
`1100110000101011` then fires at tick T+t exactly when the bit is
high and t is a multiple of 17. This theorem starts at T. It does
not exclude earlier hits. The Python tests check every earlier tick
on the listed examples, and find none.

```sh
lake build Rule30.TwoExpandTail
python -m unittest tests.python.two.test_two_expand_flight
python -m research two_expand_flight slow 1
python -m research two_expand_flight fast 2
python -m research two_expand_flight middle 3 --noise 30
```

The three high-bit examples report at 1404, 2106 and 3510, respectively.
The low-bit examples stay dark. The replay constructs just the initial
cone needed for every measurement through T+34.
