# Every Lace comparison has a live one-cell input

Consider the two arbitrary length-n binary operands u and v in
[the stationary Lace circuit](../cutoff/README.md). Each first
operand reaches a specific cell before the machine processes
the second. On the ordinary Rule 30 trajectory that cell equals
the corresponding bit of u. **No edits are needed to run the
comparison or detect exhaustion.**

A separate experiment may replace just that one cell, in either
direction, at any subset of the contacts. Let p denote the sequence
of resulting values. The same 16-site alarm now appears exactly once
at tick 13572n+192 if Bobbin Lace on p,v exhausts. It stays silent
forever otherwise. This holds for any number of contacts, including
when an earlier change moves later contacts in both space and time.

## A two-edit example

The ordinary run with 1011 and 1101 has two mismatches and stays
silent. On a second trajectory with exactly the same initial cells,
change the second and third live operands to agree with 1101.
The detector now rings at 54480.

| Pair | Ordinary tick, site | Diagnostic tick, site | Operand before → after |
|---|---|---|---|
| 0 | 432, 32984 | 432, 32984 | 1 → 1 |
| 1 | 2772, 31738 | 2772, 31738 | 0 → 1 |
| 2 | 5172, 30552 | 5112, 30492 | 1 → 0 |
| 3 | 7572, 29366 | 7452, 29246 | 1 → 1 |

After i completed pairs with h mismatches so far, the next contact is

```
t = 432 + 2340i + 60h
x = 132 + 8266n − 1246i + 60h − 212
```

The ray x−t is therefore independent of every earlier result.
Changing a comparison can move later contacts 60 ticks earlier or
later. In the diagnostic the experimenter supplies the interventions
and chooses their dates. Generating them from another machine with
no external controller remains open.

## Why one bit suffices

At the contact the current trit is either 0 or 1. Their sixteen-cell
encodings differ in three places. Only offset eight needs changing.
Both following instructions accept the partially modified packet
and reproduce exactly the effective trit, time and remaining tape
required by the supplied bit. The remainder of the eastern row is
arbitrary. [The finite certificates](../../../Rule30/CollisionCutoffPin.lean)
cover both original values, both replacements, both next instructions
and all three seam conditions.

* [Feed](../../../Rule30/CollisionCutoffFeed.lean) composes these contacts.
* [Cone](../../../Rule30/CollisionCutoffCone.lean) and
  [Arrival](../../../Rule30/CollisionCutoffArrival.lean) bound the affected
  sites and show how the resulting trit reaches the guard tiles.
* [FeedAlarm.response](../../../Rule30/CollisionCutoffFeedAlarm.lean) proves
  the full occurrence law at every tick. The cutoff still prevents
  any later false alarm.
* [Contact](../../../Rule30/CollisionCutoffContact.lean) gives the exact
  update rule, sampling before each edit. Theorems `physical`,
  `eligible`, `selected` and `ordinary` prove the contact value,
  the absence of other interventions and full agreement with ordinary
  Rule 30 when each bit is unchanged.

## Replay

```sh
make orbit_fast preload_fast
python -m research collision_cutoff_pin 1011 1101
python -m research collision_cutoff_pin 1011 1101 --supply 1101
COLLISION_CUTOFF_PIN_FULL=1 python -m unittest discover -s tests -p test_collision_cutoff_pin.py
```

The extended test checks all triples of words through length two,
then three four-pair trajectories. Each replay samples the actual
pre-edit bits and the physical trits formed after them.
