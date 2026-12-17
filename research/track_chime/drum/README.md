# Two delay channels can drive the moving reader

[Ray](../ray/README.md) followed one continuous path but used an
external calendar. The new reader needs **no dates, coordinates,
queue length, write address or arithmetic comparison of waits**.
After loading, it uses finite control, a local bit sensor and two
adjustable delays.

The distinction between this and an intrinsic alarm matters. **The
controller and both delays are external.** They can take arbitrarily
much storage. Rule 30 supplies the changing physical cells and their
evolution. It has no known implementation of the delay channels or of
the cursor following those cells. Universality remains open.

## How to run a command

A delay transfer takes one ordinary Rule 30 tick per unit. Each
tick removes one unit from the active bin and deposits one unit
into an empty receiving bin. On a stretch transfer it deposits
eight units instead. The sensor takes its usual local step at
every tick, including during transfers. Call the two delay lengths
Q and U.

1. Arm the sensor where the previous command left it. It listens
   until a lost beat and follows that cell's eastward light ray.
2. Perform fourteen Q transfers and take the first sample. Take two
   further samples separated by two Q transfers each.
3. Perform the operations below. Stretch Q on the last listed Q
   transfer, then process the outgoing bits.
4. Rotate to the next rule of the fixed cyclic table and arm again.

| Samples | Q transfers after reading | Bits to process on U |
| --- | ---: | --- |
| All equal | 511 | The current appendant |
| Ends equal, middle opposite | 512 | None |
| Ends unequal | 512 | A single timing zero |

For each outgoing zero do two U transfers. For each outgoing one
do three. Stretch U on the last transfer for each bit. The timing
zero is used after exhaustion so that both channels grow together.
It does not add a bit to the halted source tape. Every later
command reports empty.

Each channel starts at a constant for the fixed rule table. The
loader takes a unary length prefix and a single pass over the input.
After an initial fixed wait, the prefix doubles both timers for
each token. Processing literal bits uses the same U operation as
an appendant. Seventy-five Q transfers finish the startup. The
initial row also contains the literal tape and table header.

## Up to 128 chances per command

If the first triple is unavailable, the observer can take another
one starting four Q transfers later. Consecutive triples share
one endpoint. Even copy 127, counting from zero, finishes before
the next arm. Each copy used up four transfers of the remaining
wait, so remove four for each skipped copy. The final transfer
still stretches Q.

Lean proves that an arbitrary successful choice per command
restores the **entire next state**, including the moving cursor,
the Rule 30 configuration and both timers. The guarantee covers
omitted copies. It assumes the chosen triple is read correctly
and the steering steps still run.

## Why it works

For a tape w let D(w) be its base-eight value, first bit least
significant, using digit 2 for zero and 3 for one. The proof keeps
the invariant

```
opening time = (76 + D(w)) × Q
U = 8^length(w) × Q
```

A live symbol with digit h contributes hQ. Consuming it makes the
new scale 8Q. Appending a word v adds D(v)U. The required interval
between openings is therefore (532 − h)Q + D(v)U. The sample triple
already consumed 18Q. The remaining head transfers are 511 for a
one and 512 for a zero. When w is empty, U equals Q, and the timing
zero fills the last 2Q of the required 532Q.

The transfer rule builds all of this into elapsed physical time.
The proof uses the invariant to verify the reader. It gives no tape
contents to the running controller after startup.

## Reproduce the last-copy rescue

```sh
python -m research track_chime_drum 127 127 0
python -m unittest discover -s tests -p 'test_track_chime_drum.py'
```

The [replay](track_chime_drum.py) batches each delay into a tick count.
The SIMD driver adds those counts to order probes across four
independent rows. It advances the actual raw suffixes at every
ordinary tick. On the one-rule table that appends `0` to a high,
starting with `1`, the final copies of the first two visits and
the first copy of the third give the following readings.

| Visit | Arm | First sample | Bits | Result |
| --- | ---: | ---: | --- | --- |
| 0 | 165,675,008 | 1,260,388,352 | 000 | One |
| 1 | 1,308,622,848 | 10,066,329,600 | 101 | Zero |
| 2 | 10,200,547,328 | 12,079,595,520 | 110 | Empty |

## Lean proof map

* [Tick](../../../Rule30/TrackChimeDrumTick.lean), [Cost](../../../Rule30/TrackChimeDrumCost.lean)
  and [Cycle](../../../Rule30/TrackChimeDrumCycle.lean) define transfers,
  the relative schedule and the cyclic controller.
* [Sync](../../../Rule30/TrackChimeDrumSync.lean) and
  [Boot](../../../Rule30/TrackChimeDrumBoot.lean) prove the orbit invariant
  and fixed initial delays.
* [Result](../../../Rule30/TrackChimeDrumResult.lean) gives `Drum.universal`
  and `Drum.forever` for the [fixed five-phase source](../../penta/overview/README.md).
* [Copies](../../../Rule30/TrackChimeDrumCopies.lean) and
  [Rescue](../../../Rule30/TrackChimeDrumRescue.lean) prove `Drum.maintained`
  and `Drum.restored`, including feedback after missed samples.
