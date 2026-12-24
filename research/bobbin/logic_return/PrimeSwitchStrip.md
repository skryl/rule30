# An interior head that rewrites its own test

A four-tick operation recurs at arbitrarily late times on one growing
Rule 30 word. It writes two bits, reads them back and advances into one
of three continuations. The active word and the distance from the
right-moving light front both tend to infinity. The theorem holds
for **every finite payload** with the same eleven-bit header.

[Strip.live](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripLive.lean)
combines the statements on one ordinary orbit. The [earlier
light-front restriction](PrimeSwitchScanEdges.md) concerns observations
at bounded offsets. Here the head leaves every such region.

## What moves

Bits below are in increasing physical site order. Place the following
word at site 1, with a one at site 0, alternating cells farther west
and all zeros farther east.

```
…10101   10001111000   payload   1   000…
         └──────── active word ──┘
```

Each tick produces one more cell at the east. At the west, count all
new leading `01` pairs that have settled into the alternating background.
They are now outside the active word. This is a description of the row.
No physical cell is moved, written or deleted by the observer.

For an equivalent finite-word update, apply Rule 30 to the overlapping
triples of `1 W 00`, then remove leading `01` pairs. The west boundary
advances by zero, two or four sites. Faster-than-light movement is
erasure of already matching cells. The number of sites to remove is
visible locally.

* [Strip.width and injective](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStrip.lean)
  prove the length law and one-step injectivity on trimmed words.
* [Strip.retained](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripWord.lean)
  and [Strip.running and Paint.unique](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripPhysical.lean)
  identify the word and both boundaries in the exact physical row.
* [Strip.backNext, cap and roundTrip](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripInverse.lean)
  give an explicit inverse. Add two `01` pairs, invert Rule 30 from
  the blank east and trim the recovered west. The inverse needs no
  record of earlier boundary positions.

## The branch

Suppose the active word starts `00 cd ef …`. It holds still at the
west for the first tick and writes `1 c (c OR d)`. These new bits
choose the next move. For a nonzero pair the head returns as `00` and
writes `(NOT c, c AND d AND (e OR f))` in place of `cd`.

| Initial pair | After two ticks | First west-boundary advance |
|---|---|---|
| `00` | Advance | 2 ticks |
| `01` | `00 10` | 6 ticks |
| `10` | `00 00` | 4 ticks |
| `11` | `00 0(e OR f)` | 4 ticks for `ef=00`, otherwise 8 |

[Ready.read, Ready.decide and Pair.update](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripControl.lean)
and [the exact delays](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTiming.lean)
allow every continuation, interpreted with trailing zeros.

The recurrent `00 10 efg …` instruction writes a new selector
`e OR NOT (f OR g)` two ticks in. At tick four the move and the next
prefix depend on that result.

| Original `efg` | Pairs absorbed at the west | Change in active width | Next prefix |
|---|---:|---:|---|
| `1**` or `000` | 1 | +2 | `110` |
| `01*` | 1 | +2 | `00` |
| `001` | 2 | 0 | Unspecified |

[Pair.written and Pair.routed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripRoute.lean)
and [Pair.action](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripMeasure.lean)
prove the table. To select these three exits respectively, prefix any
common payload with `0000000`, `0000010` or `0000001` inside the
eleven-bit load. [Strip.programmed and exits](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripLive.lean)
put the instruction at tick 3 and the exit at tick 7. Each alternative
differs from the first in one initial site.

## Why it recurs

1. The first ten header bits satisfy the [inverse stripe
   certificate](../../coupler/stripe/README.md). The eleventh bit
   rules out that certificate one tick later at its only possible
   location. Any later occurrence would force that one.
   [Root.noGate and Root.unique](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripGate.lean)
   use invertibility to separate every pair of times and payloads,
   even after discarding absolute position.
2. There are only finitely many short words. Eventually the word exceeds
   any fixed width forever. The west boundary also advances at least
   two sites every nine ticks.
   [Root.growing and Root.interior](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripGrowth.lean)
   make both statements precise.
3. If the head forever avoided a nonzero `00` test, its width plus its
   first bit could rise by at most two from the start of that interval.
   [Strip.controlled and limited](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripEscape.lean)
   prove the bound. [Retry.soon](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripRecur.lean)
   forces a `00 10` instruction within nine ticks of each nonzero test.
   Thus this exact write, retest and advance recurs arbitrarily late.

The inverse can recover a loaded payload and the elapsed time by walking
back to the first header. This is an off-line check. The automatic
operation does not use that computation.

## A count with a conditional exit

A second initialization uses the same head and exteriors. Give it
`4n+2` zeros followed by `110b`, any payload and a final high bit.
Every two ticks the encoded count goes down by one and the body grows
by four cells. The total width stays fixed during this count.
The control bit `b` survives. At tick `2k`, for `0 ≤ k ≤ n`, the
literal bit at site `2k+3` equals one exactly when `k=n`. At zero
the bit at site `2k+6` is `b`. It selects a further four ticks for zero
or eight for one before the next advance.

[Strip.decrement, countdown and zeroTest](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCount.lean)
and [Strip.countPayload, countSite and countAtZero](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripStock.lean)
cover every count and payload. The test comes from the changing
register. Its initialization still determines the initial count.

## Loading the count on the growing orbit

The count and the recurrent instruction can share an orbit. For any
nonnegative `m`, place this word at site 1 with the same exteriors.

```
1000111010   (001010 repeated 2m times)   00101011100   b   00   payload   1
```

[Launch.runFour](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripLaunch.lean)
proves that after **four ticks** the active word is the count above
with `n = 3m+1` and a reversibly encoded body. Each six-cell block
passes through `011011`, `010010` and `111111` before becoming
`000000`. The input has the other ten-bit Gate header. It too
excludes any later Gate. The same proof of unbounded growth and
recurrence applies.

[Launch.arrived, signal and connected](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripConnected.lean)
put these events on one ordinary trajectory. At tick `4+2k` the
zero test is site `2k+13` for `0 ≤ k ≤ n`. At zero, site `2k+16`
is the original pin. Flipping just the initial bit at site `12m+22`
chooses a four- or eight-tick delay at this arbitrarily late test.
A `00 10` instruction occurs within nine ticks of zero and recurs
arbitrarily late, with unbounded active width. The first countdown
is a prepared operation. Nothing resets it to a fresh chosen value.

## Replay and limits

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip --steps 1024
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip 10100 --count 512
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip 10100 --launch 85 --steps 512
```

The [independent replay](bobbin_logic_return_tail_prime_epoch_switch_strip.py)
compares every cell of the interval and both flanks on every tick.
With the empty payload, AVX-512 replay reached site 419 and width 618
at tick 1,024. It saw 49 high exits, 56 ready exits and 16 double
advances. The count replay reached zero at tick 1,024 in both cases,
with body length 2,054 and the two different exit delays.
The combined launch with `m=85` differs only at site 1,042. Both
runs reach zero at tick 516 with body length 1,038 and advance
at ticks 520 and 524 respectively. Both execute 60 completed
`00 10` instructions in the tested windows.
These are finite checks. Lean proves recurrence of the instruction.
It does not establish infinite use of each of the three exits.

The remaining problem is to encode independent records that can be
accessed and reloaded during the recurrence. The control table gives
no general way to prescribe later branches. The count consumes its
initial value. Reversibility of the word alone gives no general
on-board decoder. A universal simulation and an exact halt signal
for that simulation remain open.
