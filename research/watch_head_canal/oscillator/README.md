# A stationary oscillator for Cable

Site 2 has a period-eleven rhythm. The first departure on a positive
input is a missed high. One tick later the four sites from −2 to 1
read 0011 for the first time. A negative input leaves the oscillator
intact forever, including while its Queue keeps writing.

The [compact version](../near/README.md) reuses the two-counter
Watch receiver. The same site 2 sees the break earlier, with a
smaller patch and the same moving computation.

The oscillator starts at tick zero and reads

```text
01111011111 01111011111 01111011111 ...
```

Three tests agree on the promised inputs.

* Compare site 2 with its own value eleven ticks earlier and look for
  a high becoming a low.
* Look for two consecutive lows at site 2.
* Look for 0011 on the four fixed sites from −2 to 1.

All three tests run at every ordinary tick. None needs an input
length, reference phase, moving head or expected alarm time. The first
two are properties of a single temporal column. The third is a fixed
spatial detector. The period and the correspondence between these
tests come from [Flare Heartbeat](../../compass_queue/flare_heartbeat/README.md).

## One receiver across different input lengths

Choose a capacity `B`. Use exactly the same western apparatus and
the same finite interval for every [Tide](../tide/README.md)
input of length at most `B`. Install the [Cable](../cable/README.md)
transmitter without changing its bits. This permits different raw
arrival times and different numbers of full generations even across
a single input length.

Let `T = 64·Duel.budget(B)`, where the latter is the SparseTag source
time bound. Place a positive Flare key at index `8T+10`, with pin
`p = 159+104T`. Invert the key through `T` steps against the bare
period-28 cable. This preparation is independent of the transmitter.
The period-143 Flare field is intact from the far west through site
`141+72T` at tick zero. In particular it arms the oscillator in
the same starting phase for every capacity.

The sender starts at offset `p+T−1` in these coordinates. Use its
translated bits at sites from `p−T` eastward. Through `p`, all rows
agree on every tick before `T`. By `T` the decisive bit has traveled
from a raw Queue tap to the pin. A high opens a wave that gives a
first missing high at `209T+314` and the first 0011 at `209T+315`.
A low closes the gate permanently. The untouched column has least
period eleven.

Flipping only the actual first marked moving tap in a separate
diagnostic execution both erases the mark and restores the original
oscillator phase forever. Flipping the traveling cell at any later
tick through `T` does the same. On the negative companion an edit
at the corresponding exposed cell creates a break.

## Scope

There is one prepared candidate per transmitter. Its alignment uses
the neutral prefix and remaining length. Within each equal-length
pair, alignment and timing coincide and the active data enter through
the raw launch rank. The number of live commands is unbounded on this
nonregular promise. A receiver of fixed capacity handles all promised
inputs through that size. The automatic encoding chooses capacity
equal to input length. An open-ended search for successive arbitrary
candidate launches in a single execution remains open.

## Proofs and replay

In `Rule30.SparseTag.Tide.Beat`, see `positive`, `allTime` and
`exactBreak` in [Report](../../../Rule30/WatchHeadCanalOscillatorReport.lean).
See `advancing` and `first` in
[Raw](../../../Rule30/WatchHeadCanalOscillatorRaw.lean), `healed` and
`forever` in [Veto](../../../Rule30/WatchHeadCanalOscillatorVeto.lean), and
`works`, `shared`, `veto`, `continuing`, `unbounded` and
`inseparable` in [Result](../../../Rule30/WatchHeadCanalOscillatorResult.lean).
In `Rule30.Cable.Oscillator`, `transfer` also permits changes to the
strictly higher cells on every tick of the transmission.

```sh
python -m research watch_head_canal_oscillator
python -m unittest discover -s tests -p 'test_watch_head_canal_oscillator.py'
```

The small replay uses two toy upper rows, sender contact at tick 4,
`T=120`, and the actual pin at 12,639. It evolves the whole cone of
the stationary detector by Rule 30, including every intervening tick.
One upper row gives a missing high at tick 25,394 and 0011 at tick
25,395. The other stays silent throughout the replay. A single edit
at contact interchanges these outcomes. The large raw clocks,
nonregular promise and infinite silence are proved in Lean.
