# Reading the Escort register at two fixed sites

[Escort](TWIN_GATED_BUNDLE_CHAIN_ESCORT.md) selects the next state by a
meeting of two external probes. Every d-th return pulse of the clock
alone would give a valid alternative, including pulses that reproduce
all three command fields and the stop bit. How much does the actual
Rule 30 row retain beyond those fields?

**One fixed adjacent pair suffices to read the full register given
the starts of the observation windows.** The pair is always at physical
sites 408 and 409. The first clock turn gives the input. Consecutive
clock turns give each new register value, including arrival at a halting
state. The arithmetic decoder receives two equally long strings of bit
pairs without their dates or the interval between them. It works for
every step on the fixed 719-label interpreter.

The observer still selects the windows. Any alternative candidate's
clock turn also decodes correctly to that candidate. A clock measuring
the interval between turns would get the same answer. This result
neither chooses the genuine path by a bounded local test nor establishes
universality.

## Where the register is

Write W = 181116 G d for a full period of western stock, T =
15 (8229 G − 1) d for its duration, and S = W − T for its net westward
shift. At each clock low, the translated row has front zero. The
entire region west of the low is W-periodic. The bit at the low is
zero, whereas the bit W places farther west is one. The first
disagreement with periodic continuation is therefore an exact marker,
even if W is not a minimal period.

If the marker is m cells west of 408, the pair at 408 and 409 can
locate it. Write the two columns in time order as A and B. On each
reverse pass replace them by

```text
C(t) = A(t+1) XOR (A(t) OR B(t))
(A,B) ← (C,A) with one fewer tick
```

This is an external reconstruction by left permutivity. It modifies
no cell. Recording the first A bit on every pass yields the initial
row in order 408, 407, 406, …. Among distances 0 through N, take the
greatest distance where the bit differs from the bit W farther west.
The result is m whenever m ≤ N. For a turn at physical date t the
light cone gives m ≤ t. Thus a pair of turns at dates u ≤ t needs
only N = t and two windows of N + W + 1 samples each. The cost of the
straightforward decoder grows quadratically in the window length.

| Event | Position of the marker west of 408 |
| --- | --- |
| First clock turn on input i | (2 S − 15 d) i |
| Clock turn after taking candidate n | Previous position + 3 S n |

Indeed the beam to candidate n and its new clock scan together advance
exactly 3 n whole periods. Subtracting the measured positions and
dividing by 3 S gives n. The selected successor is the unique clock
pulse reached by the data probe. The time difference is 3 T n and the
marker position records the same information spatially.

## A comparison relative to the moving front

Recentring each observation at the marker removes the displacement
used above. All sites on and west of the marker now agree. Nevertheless
any two such rows on the same front, p positive whole periods apart,
differ at a site between offsets 1 and

```text
L(p) = 2^(2 T p) + W p.
```

Otherwise two equal words of length 2 T p occur east of the marker by
the pigeonhole principle. The supposed agreement after the translated
evolution, together with left permutivity, propagates their equality
backwards across the entire western half-line. That would extend its
periodicity through the marker, a contradiction.

A single pair moving west at speed S/T from margin L(P), rounded by
flooring the displacement at each tick, therefore distinguishes all
P + 1 consecutive epochs by their length L(P) + 1 records, at any
age. The bound is exponential and depends on the requested horizon.
For two candidates n and n + d j, the same direct stop and field
tests agree. After their own data lows and d − (n mod d) further
frames, their aligned rows are (d + 1) j periods apart. The moving
pair separates their records for every positive j in the chosen range.

## Verification

The `Escort.Wake` namespace includes `marked`, `positive`, `sharp`,
`same`, `distinction`, `separate`, `registered`, `readsFinite`,
`source`, `option`, `first` and `fixed`. These results quantify over
the full permitted inputs and visits. The native replay checks just
the first transition 0 → 1 on the smaller program n ↦ 3 n + 1.
It samples the stationary pair through tick 4,608,540 and checks
both reconstructed strips against spatial samples of the same orbit.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_wake.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake
```
