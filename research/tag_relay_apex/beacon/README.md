# A stationary phase-five alarm on every Apex turn

Read only **site −884**. Slide the same fixed test by one tick at a time,
starting at zero. A match begins **2,109 ticks after the start of each
turn whose incoming phase is five**, and nowhere else. The observer
does not need to know when the turns start, how long they are, or which
landing commands are installed.

This works on a single orbit for an [infinite program](../../../Rule30/TagRelayApexBeaconStream.lean)
of arbitrary varying return maps and spin counts within the stated bounds.
For a [finite program on common stock](../../../Rule30/TagRelayApexBeaconFinite.lean)
the same test includes one last reading of the reached phase and then
stays quiet forever.

## The rolling test

For a candidate start t, require `0111001` at t through t+6. Also
require a high at each of these offsets from t.

| Supported spins per return | Additional high offsets | Samples | Window |
|---|---|---:|---:|
| 0–15 | 88, 488, 889, 1290, 1687, 2086, 2487, 2888, 3285 | 16 | 3286 |
| 0–100 | All of the above plus 3644, 4041, 4442, 4843, 5241 | 21 | 5242 |

The longer test covers every final adjustment in [Selvedge](../../../Rule30/TagRelayApexSelvedgeStock.lean).
The shorter test covers arbitrary sequences of normalized returns and
also a displaced final reader when its own spin count is at most 15.

If a consecutive word is preferred, keep `0111001` and fill every
remaining offset j of the specified window with the [open lane](../beat/README.md)
reference `baseline(2109+j)`. [Both tests](../../../Rule30/TagRelayApexBeaconWord.lean)
give exactly the same starts. These are rolling finite-window detectors.
The listed start times precede availability of the last sample by
3,285 or 5,241 ticks.

## Why unscheduled matches are impossible

At distance n the [first part of every installed turn](../../../Rule30/TagRelayApexBeaconPrefix.lean)
has the same launch and period-101 trace through tick `2161+9n`,
including the phase-five high at 2115. Two applications of left
permutivity recover the startup light cone from the common blank strip
at tick 22 and the shared western continuation at tick 662.
On this prefix the seven-tick word is already unique.

The rest of the turn can be treated as completely unknown.
For k spins it has length `2911+23k`, or `2912+23k` for the
final east-displaced reader. A candidate whose first seven ticks are
not all in the proved prefix must be at distance d between 1 and
`2918+23k` from the following launch. Both launch types have zeros
at ticks **22 through 422**. For every such d the listed offsets contain
a j with `22 ≤ j−d ≤ 422`. That sample would need to be both high
and low. This rules out every candidate in the gap, including every
crossing of a turn boundary. It also explains why the same proof
works for any [Finish](../../../Rule30/TagRelayApexReturn.lean) with the specified
geometry. After the displaced reader, [the final startup and stock](../../../Rule30/TagRelayApexBeaconTail.lean)
never produce the first seven samples.

## One replay

The ordinary spin list `10 0 0` gives turns at 0, 17552 and 34244,
then a last read at 50936. Both inputs below use the same west.
The replay checks every start whose full window fits in 75,124 ticks.

| Input | Phase sequence | Seven-tick candidates | Actual starts |
|---:|---|---:|---|
| 5 | 5, 5, 11, 5 | 127 | 2109, 19661, 53045 |
| 0 | 0, 12, 4, 13 | 124 | None |

The two complete columns differ only at 2115, 19667 and 53051.
Neither trajectory uses interventions. The fixed test uses the column
alone. The replay compares to the known phases only after matching.

```sh
make orbit_fast preload_fast
python3 -B -m research tag_relay_apex_beacon 5 10 0 0
python3 -B -m research tag_relay_apex_beacon 0 10 0 0
python3 -B -m unittest discover -s tests -p test_tag_relay_apex_beacon.py
lake build Rule30.TagRelayApexBeaconFinite
```

Phase five has to carry the desired source event. This detector alone
provides no interpretation of queue emptiness. An unrestricted stream
of instructions may require a nonperiodic west. The finite construction
uses a fixed period-101 western background and a zero eastern background.
