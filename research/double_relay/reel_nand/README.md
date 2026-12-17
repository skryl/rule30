# A generated NAND selects the next Rule 110 operation

Two adjoining [Four](../reel_four/README.md) windows on one ordinary
Rule 30 orbit implement the recurrence

```
(A, B)  →  (NAND(A, B), A).
```

The newly written NAND bit selects the operation on the next visit.
Its other operand is the previous selector. The four starting pairs
differ at **only two individual sites**. The western program, every
auxiliary site and the entire eastern continuation can all be identical.

## Physical computation

At time T = 26k the origin is J = −12k. On the eight sites beginning
there put the number 51 + 8A + 128B in low-bit-first order for k = 0.
The same encoding regenerates at every later visit. The only variable
sites are J + 3 for A and J + 7 for B.

Each four-site group is a Four window. Its low-bit-first integer 3
reads as logical 0111 and 11 reads as 1101. At T + 11 a new window
begins at J − 1. If A is high, this is the ordinary Rule 110 successor
of the second window. If A is low, this is the 0000 state produced
by Four's pulse experiment. The selection occurs through ordinary
evolution. The original pulse intervention is unnecessary.

| A B | Second window | Selected window | Integer M | Raw C at T + 12 | Returning pair |
| --- | --- | --- | ---: | ---: | --- |
| 00 | 0111 | 0000 | 6 | 0 | 10 |
| 01 | 1101 | 0000 | 6 | 0 | 10 |
| 10 | 0111 | 1101 | 11 | 0 | 11 |
| 11 | 1101 | 0111 | 3 | 1 | 01 |

The middle C contact at T + 12, J + 1 is exactly A AND B. At T + 26,
J − 9 is the NAND and J − 5 is the copied A. These are precisely the
next visit's two input sites. No observation or replacement is needed
between turns.

## Common supply

The first twelve sites immediately west of the eight input sites
contain 95, low bit first. Together with the first three fixed sites of
the input they give 12383 over fifteen sites. This command takes eleven
ticks. On the middle row the twenty-six sites just west of M contain
771637. Fifteen more ticks restore both groups in full.

The western seed is independent of the input and of the number of
turns. A finite prefix can be constructed by reversing the two commands,
first loading 771637 against the desired continuation, then loading
12383 and removing the three fixed data sites. Each application adds
38 sites of determined program. The first 38 sites, from −38 to −1,
give 6408515041 in the same convention. The Python replay checks its
faster context recurrence against this inverse construction.

`Live.periodic` proves that starting at −39 and continuing west, the
sum of a prefix length and a positive period is bounded by 2^52.
Only the prefix inside the requested cone is needed for a replay.
Every choice of the east from site 8 is allowed.

## Causal checks

* At any visit, flip A, B or both. Every other site stays unchanged
  at that moment. The entire subsequent trajectory is the one for
  the modified pair. A single flip changes the next NAND exactly
  when the other input is high. A visit sensitive to either flip occurs
  in every three visits after the first.
* Instead flip just the **generated C contact** at T + 12, J + 1.
  If A was high, this reverses the next NAND. If A was low, the
  output recovers. In both cases the copied A and the western program
  remain intact. The resulting pair feeds subsequent turns.
* An optional six-tick launch starts with just two variable cells
  c and d, at sites 3 and 6 of the ten-bit word 3 + 8c + 64d.
  The command 34 on the ten western sites produces both adjacent
  inputs ¬c and ¬d at tick 6, sites −1 and 3. The first feedback
  turn places c OR d and ¬c at tick 32, sites −13 and −9.

The ordinary pair goes around 10 → 11 → 01 → 10. The fourth start,
00, joins that cycle after one step. The first stage merges 00 and 01.
This is a closed two-bit feedback loop with a three-state recurrent
part. An unbounded supply of further independent operands remains open.

## Reproduce

```sh
lake build Rule30.DoubleRelayReelNandContact
python3 -m unittest discover -s tests -p 'test_double_relay_reel_nand.py'
python3 -m research double_relay_reel_nand 10 -n 7
python3 -m research double_relay_reel_nand 10 -n 7 --touch 1
python3 -m research double_relay_reel_nand 01 -n 7 --launch --edit 4 01
```

The first replay follows the autonomous cycle. The second changes the
contact at tick 38, site −11. It returns 11 on visit two in place of 01.
The final command toggles the generated B at visit four of a launched run.

* [Nand](../../../Rule30/DoubleRelayReelNand.lean) proves code independence,
  the two Four readings, the physical selection and the common west.
* [NandRun](../../../Rule30/DoubleRelayReelNandRun.lean) proves restoration,
  all visits, absolute coordinates, feedback and periodicity.
* [NandPin](../../../Rule30/DoubleRelayReelNandPin.lean) proves operand
  substitutions, exact sensitivity and persistence.
* [NandLaunch](../../../Rule30/DoubleRelayReelNandLaunch.lean) gives the optional
  preceding stage.
* [NandContact](../../../Rule30/DoubleRelayReelNandContact.lean) proves the
  conjunction and the entire continuation after the one-site edit.
