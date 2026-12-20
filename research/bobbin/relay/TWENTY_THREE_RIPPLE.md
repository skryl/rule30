# A carry crossing arbitrarily many adder stages

An initial Rule 30 row encodes two equal-length binary numbers and
a carry input. The numbers can have any positive finite length.
Ordinary Rule 30 updates generate the sum bits and propagate the
carry to each successive adder. The final carry keeps driving
more stages on an infinite repeating background.

The measurements are scheduled samples. They describe what happened
and do no work to supply the next carry. There is no fixed halt alarm
here. The stages still form a one-way circuit. A construction using
generated sums as reusable operand storage remains open.

## Reproduce

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple 1111001011001111 0011101010110001 --extra 8
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_ripple.py'
```

The example adds 62,159 and 15,025 to get 77,184. The replay uses
`orbit_fast` when built and otherwise uses the Python oracle. It
starts at tick zero and samples the actual orbit, including the
first carry, the relay, the per-stage carries and the sum bits.

## Where to look

Ray `n` means ordinary site `t - n` at tick `t`. Rays are indexed
from zero, running west. The low bit of a packed word is its
easternmost cell. Let `k + 1` be the number of bits per operand.

| Event | Tick | Ray | Physical site |
| --- | ---: | ---: | ---: |
| First generated carry | 1 | 46 | −45 |
| Least significant sum | 7 | 36 | −29 |
| Carry entering ripple stage j | 499 + 12j | 776 + 20j | −277 − 8j |
| Sum at stage j | 503 + 12j | 782 + 20j | −279 − 8j |

The input digits for stage j are the bits of weight `2^(j+1)`.
Stages `0 ≤ j < k` process the upper digits. At `j = k` the carry
is the overflow. For `j ≥ k`, the next two input bits are 1 and 0,
so the carry persists and the newly generated sum is its complement.
The output moves eight sites west per twelve ordinary ticks.

## Sending a real carry

The first 47 rays come from the [two-bit 23-tick tile](TWENTY_THREE_PARALLEL.md).
Choose the variant by the two least significant digits and initialize
its prefix at phase 14 or 16 according to the carry input. This is a
cropped tile with a different neighbor. The earlier proof for intact
372-cell tiles gives each neighbor a data-independent clock, so simply
placing two intact tiles side by side would hide the carry.

The modified tile emits a carry at ray 46. On each of the four
carry-producing assignments this bit rises from zero to one. On the
other four there is no rise. The next 17 rays contain the same word
`0x1b7b8` in all cases. A rising edge generates the low front marker,
while the other cases generate the high front marker. At tick 4 the
receiver supplies both the marker and the four prior trits needed for
a [speed stage](TWIN_RACE.md). A 713-ray PLUS record generates 33
pulses on a high marker and 34 on a low marker. Sampling at 33 pulses
leaves exactly the original carry on ray 776, adjacent to the first
ripple tile. The next tile uses it directly.

A separate diagnostic copy changes just the generated bit at tick 1.
With zero initial carry and equal low digits, choosing either value
forces that value at ray 776 at tick 499. In both cases the remainder
of the tape is exactly the same at tick 499. The diagnostic isolates
the connection. The arithmetic theorem uses no such changes.

## A twenty-cell full adder

At the instant a stage starts, its carry is the raw bit at ray n.
The adjacent word on rays n+1 through n+20 contains two disjoint
literal fields. Starting with `0xf8b7e`, XOR by `0x00d6` for a high
first operand and by `0xda20` for a high second operand. The masks
have no common bit.

| First bit | Second bit | Word | Next carry | Sum |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | `0xf8b7e` | 0 | c |
| 1 | 0 | `0xf8ba8` | c | 1 − c |
| 0 | 1 | `0xf515e` | c | 1 − c |
| 1 | 1 | `0xf5188` | 1 | c |

Four ticks later the sum appears at ray n+6. Twelve ticks later
ray n+20 holds the next carry. The proof allows arbitrary content
east of the incoming bit. The output boundary has the same trit
history on all eight inputs. In inverse order this is `022102212002`.
A trit records the last two rays of the tile. Value 2 means the last
ray is high, 1 means only the preceding ray is high, and 0 means
both are low.

Because the history is fixed, the compiler can prepare a desired
suffix before the run using twelve inverse scans. This preparation
depends on operand records and the fixed clock. It neither determines
nor injects the running carries. Individual fields are literal at
their stage's launch. In the full time-zero row the inverse preparation
can mix fields across records.

For the infinite continuation, the literal `0xf8ba8` word repeats
unchanged under preparation. Each of its twelve phases forces its
own outgoing inverse state within one twenty-cell period. Consequently
every length-k upper program restores the same periodic tail within
260k rays. Including the initial tile and relay, the common western
period is `0x9609d` starting by ray `10757 + 260k`. The eastern tail
is all zeros. The replay stops materializing the finite patch as soon
as it reaches that exact period and phase.

## Lean entry points

All modules below have prefix `Rule30.BobbinRelayRailTwentyThreeParallel`.
The theorem names are relative to `TwentyThree.ArrayBit.Parallel`.

| Module suffix | Result |
| --- | --- |
| `Socket`, `SocketRead` | `Socket.launch` reads any bit, its complement or the absence of a rising edge. `Socket.diagnostic` isolates the single-cell comparison. |
| `SocketCarry` | `Socket.generated`, `Socket.total` and `Socket.result` prove the initial carry, sum and speed selection. |
| `Ripple` | `Ripple.add` checks every input and leaves an arbitrary requested suffix. |
| `RippleRun` | `Ripple.arithmetic` proves the integer addition identity on Rule 30 samples. |
| `RipplePeriod`, `RippleExterior` | `Ripple.forever` proves unlimited propagation. `Ripple.exterior` bounds the initial patch. |
| `RippleBridge` | `Ripple.entry`, `Ripple.compose`, `Ripple.periodic` and `Ripple.onward` combine the physical relay, exact arithmetic and infinite continuation. |
