# One launch reads a tape of hidden symbols

A single changed cell starts a sequence of physical transfers. One
front visits arbitrarily many triples of the [period-17 tiles](../overview/README.md).
It reads one bit every 68 ticks and produces the same bit at a second
site ten ticks later. No intervening symbol can stop the next transfer.

For any finite binary word, use ordinary zero tiles on both tails.
At site 0 begin four more zero tiles. Set site 89 to the launch bit.
Starting immediately left of site 0, each group of 78 cells stores
one symbol. Read the groups from right to left. Within each group,
the three tile labels in increasing site order are 0, b, b. Data
past the finite word are zero.

Let n start at zero. The following are ordinary Rule 30 observations.

| Sample | Tick | Physical site |
| --- | ---: | ---: |
| First | 68(n+1)+24 | 74−10n |
| Second | 68(n+1)+34 | 71−10n |

[Relay.read](../../../Rule30/HiddenTileRelayCode.lean) proves that both cells
equal the launch bit AND symbol n. On the low launch the symbols stay
hidden forever. On the high launch, the same front reaches every
symbol and both readings recover the whole word in order.

[Relay.transfer](../../../Rule30/HiddenTileRelayCode.lean) also proves physical
dependence. On a high launch, take the ordinary row at the first sample
and change just the sampled cell to c in a separate diagnostic run.
Ten ticks later the second reading is b AND c. In particular, changing
a generated one to zero suppresses that transfer. Neither ordinary run
contains an edit.

The [repeated transition](../../../Rule30/HiddenTileRelay.lean) carries the same
set of admissible prefixes to the next group, independently of both
the current bit and all the unread bits. The [two finite certificates](../../../Rule30/HiddenTileRelayCheck.lean)
cover 19,375 prefix records and 33,901 successor leaves. The [local
check](../../../Rule30/HiddenTileRelayPulse.lean) covers the two samples and
the diagnostic change. All checks run in the Lean kernel.

The tape holds its symbols at installation. Successive transfers read
the next existing symbol, and no step here appends to this stream.
The two probes move ten sites west per symbol. This supplies repeated
physical transfers. A cyclic tag controller that sets fresh symbols
and a local alarm for its first marked command remain open.

~~~sh
lake build Rule30.HiddenTileRelayCode
make orbit_fast
python3 -m unittest discover -s tests -p test_hidden_tile_relay.py
python3 -m research hidden_tile_relay 1011001 --diagnostic --scalar
~~~

The [replay](hidden_tile_relay.py) returns 101100100 at both probes
on the high launch and nine zeros at each on the low launch, with
two extra symbols checked. The ordinary trajectories are sampled
on full cones and compared to an unpacked three-neighbor simulator.
Every diagnostic starts a separate evolution.
