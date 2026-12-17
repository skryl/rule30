# Separate input orbits on the eight-appendant clock

[Afterimage](../afterimage/README.md) found an exact replay. On the
[Current](../current/README.md) installation, one nonhalting input
can reproduce the entire history of a halting input from an
eastern listener's first high onward.

This variant rules out that replay. **A single stationary column
from its first high distinguishes any two different input words or
wake delays.** The comparison has an explicit finite bound for
each pair. The bound grows, so this gives no fixed-width halt test.

## Keep a copy in the returning header

For program P and input u, install the raw Track frame for
P followed by a one and then u. Boot with the usual moving input u.
The [encoding](../../../Rule30/CouplerSealCode.lean) uses the same two
periodic exteriors for all inputs.

The program ends in four zero bits. In the extended frame a
delimiter begins with 00010. To read the old n-bit header, read
n+1 sites and omit the nth. This gets the same four zeros, all
from physical sites. [Read](../../../Rule30/CouplerSealRead.lean) and
[Move](../../../Rule30/CouplerSealMove.lean) prove that the unchanged
eight appendants return on every strobe. [Path](../../../Rule30/CouplerSealPath.lean)
proves the queue invariant, parse and unique next duration for
every live command. No future command value or count is needed
for installation.

## How long until two observations differ?

Let E be the location of the initial easternmost high. The listener
at E+t wakes at tick t. Give this candidate width E+2t.
[Result](../../../Rule30/CouplerSealResult.lean) proves that if two
candidates agree from wake through the larger width plus 143
ticks, their input words, wake dates and positions coincide.

* At wake all sites to the east are blank. Farther west than
  the width the exterior is still periodic. Comparing one more
  143-site period covers that entire infinite tail.
* A rightmost disagreement reaches the column at speed one.
  Thus agreement through the bound forces complete row equality
  in wake-centered coordinates. See [Column](../../../Rule30/CouplerSealColumn.lean).
* [Orbit](../../../Rule30/CouplerSealOrbit.lean) cancels any common age
  using rightmost disagreement again. The original pin with a
  high immediately east can only occur at its starting date and
  site. [Seal](../../../Rule30/CouplerSeal.lean) proves this using the
  26 phases of the Flare packet. At a later candidate return the
  eastern neighbor is forced low. [Yard](../../../Rule30/CouplerSealYard.lean)
  recovers the input label from the original header.

This excludes exact translated replay. A finite detector could
still accept two different histories, including one on a silent
input. Selecting the genuine trial remains open.

## Checks

```sh
lake build Rule30.CouplerSealPath
python3 -m unittest discover -s tests -p test_coupler_seal.py
```

The [small native tests](coupler_seal.py) vary the boot age
independently to keep the runs short. The Lean proof uses the
actual boot age and arbitrary finite inputs.
