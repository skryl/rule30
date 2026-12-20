# A computed address selects data on a separate tape

Supply three arbitrary bit strings F, G and P. The first two occupy
disjoint cells east of the receiver. The payload P occupies a different
tape to the west. Number bits from zero. On an ordinary Rule 30 orbit,
let k be the first position where F and G are both high.

| What to observe | Physical site | Tick |
| --- | --- | --- |
| First read of P[k] | 15 | 1,265 + 2,652 k |
| Second read of P[k] | 12 | 1,275 + 2,652 k |
| First occurrence of `1100110` | 2 through 8 | 1,291 + 2,652 k |

If there is no match, the stationary detector is silent forever.
The alarm reports existence of a match, **independently of the payload
value**. A user can retain two recent samples while watching for the
fixed word. The preceding samples are data. They are never needed to
decide whether an alarm occurred.

For example, with F = `1011`, G = `0111`, and P = `0110`, two positions
match. Position 2 wins. The AVX512 replay reads one at tick 6,569 and one
at tick 6,579, then sees the first marker at tick 6,595. Changing just G
to `0101` instead selects P[3] and the first marker arrives at 9,247.

## What physically computes the address

Each 390-cell slot starts at site 16 + 390 k. One input changes two
sites, at offsets 180 and 181. The other changes fourteen sites between
offsets 135 and 171. There is no precomputed conjunction or winner in
the initial conditions.

The three dormant combinations repeat every 17 ticks in a right-moving
frame. On arrival of a standard [relay](../relay/) front they all take
exactly 340 ticks to pass it west, whatever follows on the east. The
fourth combination launches a fresh front in 153 ticks. Multiple matches
can launch simultaneously. The first front to reach ray 16, meaning
physical position 16 + t at tick t, arrives at T = 153 + 340 k.
An open-boundary proof makes that statement independent of the entire
eastern continuation beyond the winning slot.

The western tape W can contain arbitrary bits. Its n-th symbol is read
at tick T + 68 n + 24 at site 16 + T − 10 n + 6. Hence the symbol
reaching site 15 has n = 16 + 34 k. To present an ordinary array, store
P[k] at W[16 + 34 k] for every k, with unrelated positions free. This
arrangement does not depend on F, G or the computed k. The front continues
through W[16 + 34 k + i] for every i, at intervals of 68 ticks and ten
sites farther west.

A separate diagnostic changes only the raw first sample at site 15.
The resulting sample at site 12, ten ticks later, is P[k] AND the
written value. The normal program makes no such intervention.

## A one-site query version

Two ticks later the first operand at k occupies exactly one raw site,
199 + 390 k. Replacing that cell is provably equivalent on the **entire
row** to changing F[k] and re-running the two ticks. This gives a
direct query representation, leaving G and P fixed. Starting on that
row subtracts two ticks from each date in the table.

The proven statements allow arbitrary streams. For finite data with zero
padding, the exteriors are fixed in both period and absolute phase, 26
cells on the west and 390 on the east. The first read is selected within
one evolution. The machine still consumes the stored tape in one direction.
An unbounded sequence of rewrites and further data-dependent selections
on the same orbit remains open.

## Connecting the selected address to a second circuit

A 764-cell converter accepts the same launch from the east and exposes
a period-34 connection at **any** ray j. All cells west of j are freely
chosen. For the first matching k, the output is the usual 20-bit low
code at tick 744 + 340 k. Every earlier tick supplies the effective
phase-34 pair, starting at phase 22. Without a match the pair continues
forever. Western circuits can therefore wait for this computed delay
without knowing the winning address or even whether one exists.

For F = `1011` and G = `0111` the converter produces its first low code
at tick 1,424. The [replay](hidden_tile_follow_pair_bridge.py) watches
the effective pair until its first departure and then checks all 20 bits.

## Verification

* [Disjoint masks and certificate checker](../../../Rule30/HiddenFollowPair.lean),
  [first transfer](../../../Rule30/HiddenFollowPairData.lean) and
  [second transfer](../../../Rule30/HiddenFollowPairQuery.lean).
* [Composition](../../../Rule30/HiddenFollowPairFlight.lean),
  [launch](../../../Rule30/HiddenFollowPairLaunch.lean) and
  [simultaneous inputs](../../../Rule30/HiddenFollowPairStore.lean).
* [First hit, output and causal check](../../../Rule30/HiddenFollowPairAlarm.lean)
  and [one-site queries and continuation](../../../Rule30/HiddenFollowPairProbe.lean).
* [17-to-34 converter](../../../Rule30/HiddenFollowPairBridge.lean)
  and its [certificate](../../../Rule30/HiddenFollowPairBridgeCheck.lean),
  with 1,666 checked prefixes across 592 stages. See
  [the generator](hidden_tile_follow_pair_bridge_proof.py).

The two slot transfer tables represent 60,683 prefixes across 410 stages,
including endpoints. The [generator](hidden_tile_follow_pair_proof.py)
first projects possible rows forward, then computes sufficient prefixes
backward. Lean separately checks each transition and every input branch.
The tables are proof evidence and never enter the simulator.

Run from the repository root after building `orbit_fast`.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_pair 1011 0111 0110 --diagnostic
python -m research.hidden_tile.follow.hidden_tile_follow_pair 1011 0111 0110 --direct
python -m research.hidden_tile.follow.hidden_tile_follow_pair_bridge 1011 0111
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_pair*.py'
```

The simulator scans all ticks up to a bound depending only on the input
length. It locates the data samples from the observed first match.
