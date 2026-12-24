# A half adder across any distance enters WestEight

For every positive n, an isolated bit at +7n arrives at a half
adder at tick 8n. A simple moving detector marks that tick. The
same orbit then runs any prescribed finite list of
[western commands](TWIN_GATED_WEST_EIGHT_COMMAND.md) before
continuing [WestEight](TWIN_GATED_WEST_EIGHT.md) forever.
With no intervening commands the first ordinary gate selects the
sum or carry.

[Initial row](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryLaunch.lean) ·
[Arithmetic](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryResult.lean) ·
[First arrival](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryMarker.lean) ·
[Continuation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryProgram.lean) ·
[Replay](bobbin_relay_rail_twin_gated_west_eight_entry.py)

## Two approaching signals

Place the following bits, with arbitrary trailing data from +7n+6.

| Initial sites | Contents |
|---|---|
| −9n, −9n+1 | u XOR z, NOT u |
| −9n+2 through +7n−1 | Zeros |
| +7n | NOT v |
| +7n+1 through +7n+5 | Zeros |

Here u and v are the two operands. The bit z selects the result.
Changing only v changes precisely the one cell at +7n. The
western patch before −9n is prepared from n, u, z and the chosen
continuation. It is independent of v and of all trailing data.

The two western bits travel east at unit speed, returning to
their original values on even ticks before contact. The other
signal travels west. Eight ticks turn its six leading bits into
the little-endian number 19 for v=0 or zero for v=1. Both
numbers recur on the next eight ticks of free travel. The
[gap proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryFlight.lean)
iterates this description until the [final block](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryMeet.lean).

Let A be u AND v and S be u XOR v. At tick 8n the six bits
starting at site −n are exactly

```text
A XOR z     S     0     0     NOT v     0
```

When the ordinary controller starts immediately, site −n−1 at
tick 8n+8 holds A if z=0 and S if z=1. In particular choosing
u=NOT z always transmits v.

## Arrival and preservation

At ticks 8j sample the OR of sites −j−1 and −j−3. Both are low
in the blank gap for all j<n. At j=n the requested western
header has a high in at least one of these two positions. This
works for all command modes and for direct entry to WestEight.
Only the first detection is used.

The [western inverse](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryBack.lean)
uses the known pair at the eastgoing edge to reconstruct the
requested western profile one tick at a time. It accepts *any*
target half-row. For a program of length m followed by ordinary
WestEight the [background theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryTails.lean)
bounds the western patch by 5+545(n+m) sites outside the common
period 65. With finite trailing data the east is eventually blank.

The entire [incoming register](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightEntryRegister.lean)
is proved by the same shifted Rule 30 recurrence used for
commands. It determines all the trailing data for fixed controls
and operands. The program acts directly on that register.

The arrival signal is a controller marker. Its date is encoded
in the western preparation. There is a blank approach before
the ordinary controller starts. This proves neither arbitrary
distance sensitivity of a running WestEight gate nor repeatable
address selection or source halting.

## Checks

[Six tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight_entry.py)
include the scalar inverse, comparison with the native inverse,
all operand cases, register preservation and command continuation.
The AVX-512 run at n=1024 placed the eastern bit at +7168,
verified the first arrival at tick 8192 on all eight input triples
and checked selection. A further launch used twenty commands
and 64 ordinary turns.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryProgram
make orbit_fast preload_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_entry
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_entry --n 1024
```
