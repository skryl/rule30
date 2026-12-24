# A changed count drives a westward chain of gates

One physical zero test supplies the first operand of a sequence of
Rule 30 operations. Each result becomes the next operand **one tick
later**, and the last result returns every four ticks forever. The
sites and dates of all of these operations are the same across an
entire input square. No probe, steering or external branch selection
is used to produce them.

[Arithmetic input](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveStart.lean) ·
[Program and output](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveMachine.lean) ·
[Dependence on the rear](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveResult.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave.py)

## Reading the gates

Use the [two-register debit](TWIN_GATED_BUNDLE_REREAD.md) with
front i and rear j, both at most N. Write B = 45878N + 634. A legal
debit leaves k = i − [j ≠ 0] nonnegative. At T = 28 + 15(62 + B)
and site T − 907 the physical cell reads [k ≠ 0].

For gate s, take t = T+s and u = T−907−s. Read three cells.

| Tick | u−2 | u−1 | u |
| --- | --- | --- | --- |
| t | b | a | r |
| t+1 | | b XOR (a OR r) | |

The result is **at the input of the next gate**. A low a passes
or complements r according to b. A high a forces a constant. The
literal pair (0,1) implements a zero test. Any list of literal pairs
is supported. A NOR chain uses b = 1 throughout.

The original eastward diagnostics survive on the same orbit.
At T+15r, site T+15r−907, the first low occurs at r=k. The
[rear read](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveMemory.lean)
still uses exponential forward dates. Neither diagnostic steers the
westward chain.

## Carrying the answer forever

The western half-line ending at u−1 evolves independently in
coordinates that move one site west per tick. Index that half-line
from east to west, starting at zero. Its update is
`x'[i] = x[i+2] XOR (x[i+1] OR x[i])`. After the finite program,
the entire half-line agrees with a periodic solution. These hexadecimal
words give one spatial period, least significant bit first.

| t mod 4 | 28-bit word | a | b |
| --- | --- | --- | --- |
| 0 | FC9B460 | 0 | 0 |
| 1 | C1F9368 | 0 | 0 |
| 2 | D183F26 | 0 | 1 |
| 3 | 4DA307E | 0 | 1 |

The two complements in each four ticks restore the result. Opposite
answers stay opposite at **every** subsequent tick. For example,
set i=1 and compare j=0 with any j>0 using the same nonconstant
program. An additional [propagation theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveReach.lean)
proves that for any d≥0 and any time after completion, the two runs
differ at least once in the next d+1 rows on one of the lanes d and
d+1 sites east of the travelling output. Agreement on those lanes
for the whole interval would recover identical output cells by
left permutivity.

## Fixed backgrounds

The [compiler](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveCommand.lean)
works backwards from the periodic half-line. Each instruction
inserts a and b and reconstructs the rest of its predecessor.
The arithmetic pulse history up to T is the same for every legal
input of that size. A second inverse scan accounts for that shared
history. The entire western patch depends only on capacity and
instructions.

[Twenty aligned cells](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveSync.lean)
of any periodic phase suffice to synchronize all four possible
predecessor pairs. This gives a conservative bound of 48 cells of
extra input per tick. Since 2T mod 28 always equals 20,
[the absolute western phase](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveInput.lean)
is independent of both input and program. The east is blank.

This is a finite program on one live arithmetic bit. The propagation
theorem distinguishes two runs and supplies no addressable memory or
new instruction stream. A growing counter still needs a way to use
the generated values to choose a later operation.

## Checks

The compact replay uses smaller stage counts with the same pulse
alignment and fixed absolute western phase. For front 1, rear 0
versus 87, the gate at tick 18,448 sends opposite results into the
periodic continuation. The full run checks 30 ordinary orbits and
2,048 periodic transfers per orbit. The infinite statements above
come from Lean.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveResult
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave --full
```
