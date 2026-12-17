# A single generated bit selects the next Apex tag append

The [stationary Apex tag register](../tag/README.md) runs the
program ε, ε, 011. Its three visits take 52,140 ordinary Rule 30
ticks. Start with either 011 or the empty tape. Both use the same
western continuation, the same clocks and the same periodic exteriors.

On each lap, the head reading at site **−619** at tick **36,027**
distinguishes the two cases. The received message at tick **51,752**
contains the complemented head reading at site **168**. At this site
the physical dependence can be tested in both directions.

| Start | Tape before print | Site 168 | Ordinary next tape | Next tape after flipping 168 |
| --- | --- | ---: | --- | --- |
| 011 | 1 | 0 | 011 | ε |
| ε | ε | 1 | ε | 011 |

There are 388 ticks from that message to the next lap. Either input
and either imposed bit value give the same selection law. Low prints
011 and high leaves the register empty. The original orbit needs no
interventions. In the comparison orbit a single flip changes the branch
permanently, and a second flip at the same site any number of laps later
restores the initial register state and western tape. Nothing in these
claims requires the entire Rule 30 row to return.

## The changed signal comes back

For lap index `m` starting at zero, put `D = 52140m + 51752` and
`R = D + 388`. Change only site 168 at tick D. Read that site again at
`D + 52140`, then every 52,140 ticks. The comparison and ordinary runs
differ on every such reading. The seven occupancy and seven data taps
of the next visit recover the full selected tape.

At the fixed sensor **−884**, the two time series differ **exactly**
at ticks `R + 17380n + 2115` for every nonnegative n. The sparse and
dense 3,286-tick detectors agree at every possible start. On a live
input the edited run has detector starts `R + 17380n + 2109` and
none earlier. On an initially empty input the edited run has just
the starts `17380n + 2109` strictly before R. These statements include
every window overlapping the edit and the return. The proof uses the
unchanged western light cone before R and the guaranteed run of zeros
22 through 422 ticks after R.

## Selective omission behind four older bits

A second experiment changes **site 177** on the same message row. The
ordinary print on 11011 produces 1011011. The edit produces 1011,
preserving all four surviving bits and removing the three-bit append.
The same edit leaves the result unchanged for every one of the other
fifteen physical print labels. Six labels can arise on a legal print
visit. This behavior can be tested after arbitrarily many complete
laps from the input 1011011. The comparison continues on the productive
1011 loop.

## Scope and replay

These are causal tests of a bounded register. External edits are used
only in the comparison runs. No unbounded tag dictionary or source
universality follows. The formal encoding theorem uses one pair of
periodic exteriors. The replay installs a finite number of visits,
plus an additional full visit for the last rolling windows. It
checks actual occupancy, data, complete messages, the entire installed
western continuation, the final phase packet and the fixed sensor
column. The tests also reconstruct every route certificate in the
two check modules.

```sh
lake build Rule30.TagRelayApexTagLatchRead
python3 -m research tag_relay_apex_tag_latch
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_tag_latch.py' -v
```

The Lean namespace is `Rule30.TagRelay.Apex.Tag`. The principal results
are `Select.changed`, `Select.omitted`, `Select.switch`, `Latch.gate`,
`Latch.switch`, `Latch.persistent`, `Latch.rearm`, `Latch.selects`,
`Latch.difference`, `Latch.detected`, `Latch.slots`,
`Latch.selective_slots` and `Latch.physical`.
