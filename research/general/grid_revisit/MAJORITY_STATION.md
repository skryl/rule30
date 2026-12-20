# A fixed site for population-indexed lookup

A finite row contains n vote pins and two independent columns D, E
of n+1 bits each. The number i of high votes selects a row. The
first marked read gives D[i] at **site 0**. A second physical operation
combines it with E[i], and a third increments the result.
All sizes and inputs share the same observation sites.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_station 101 0010 1101 --flip
```

In this example, the selected row is 2. Its first cell at tick 15777
is high. The OR and the resulting carry are high. The diagnostic
run flips the one generated bit at site zero. Both subsequent
results become low with no other change.

## Why the site stays fixed

One [lookup record](MAJORITY_LOOKUP.md) occupies 984 rays and pays
for 672 ticks. A complete extra pulse advances the live site twelve
places east. Consuming 26 pulses per query covers exactly the
312-place difference.

Each vote is first written to the running low bit by W. Twenty-six O
instructions with fixed low operands then issue twenty-six pulses if
that bit is high. This step uses the vote at the same one initial
position for all twenty-six additions. The initial row has blank
exteriors outside [−939−5520n, 117+2106n].

| Variable, indexed from zero | Its only physical site |
|---|---:|
| Vote j | −26 + 2106n − 6642j |
| D[j] | −26 − 4536n − 984j |
| E[j] | −306 − 4536n − 984j |

Start at tick 201 + 4536n and sample every 984 ticks. At the first
marked sample time t let B = D[i] OR E[i].

| Tick | Site | Earlier samples | First marked sample |
|---|---:|---:|---|
| t | 0 | 1 | D[i] |
| t + 4 | 4 | 0 | 1 |
| t + 168 | −78 | 1 | B |
| t + 172 | −74 | 0 | 1 |
| t + 336 | −156 | 1 | 1 |
| t + 340 | −152 | 0 | 1 − B |

The sampler uses a length-dependent starting time and the first
marker on that schedule. Between-sample and post-selection behavior
is unrestricted. The result drives an OR and an increment. [Nested lookup](MAJORITY_TREE.md)
allows further address levels in an explicit tree. A common outgoing
port for reuse by arbitrary later lookups remains open.

[Station](../../../Rule30/GridRevisitMajorityLookupStation.lean) and
[StationControl](../../../Rule30/GridRevisitMajorityLookupStationControl.lean)
give the generic fixed-site geometry and intervention.
[Population.lookup](../../../Rule30/GridRevisitMajorityLookupPopulation.lean)
proves the full result for every n, including zero.
[Pins](../../../Rule30/GridRevisitMajorityLookupPopulationPins.lean)
proves `outside`, `vote`, `data` and `fixed` for the loader.
