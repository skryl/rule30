# A recurring mixed output beyond the loaded data

For every positive loaded width n, one of three literal output
lanes computes a joint nonlinear function of **one lower register
bit and the independently supplied arithmetic bit**. After fixed
input and output polarities this is AND. The lane lies 3, 7 or 12
sites east of the arithmetic tap. At the instant of loading,
everything from that tap eastwards is identical across lower-word
choices with the same arithmetic input. The output develops there
under Rule 30 alone.

[Four-case theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixOutput.lean) ·
[Initial independence](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixPartition.lean) ·
[Local proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixUnequal.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix.py)

## The actual comparison

Use the [loaded register](TWIN_GATED_PARITY_WAVE_WAKE_PORT.md)
with a fixed template, alignment and guard. Fix the front to one.
A positive rear produces a low arithmetic bit after the debit.
A zero rear produces a high bit. The receiver only depends on
the lower word. At the loading date, lanes strictly west of the
arithmetic tap are exactly that receiver, independently of the
counts. From the tap onwards the entire half-line is exactly the
arithmetic machine, independently of the receiver.

The theorem selects two lower words differing at just one logical
coordinate, one output offset, one time and one stride. For each
combination of the data bit and the arithmetic bit, inspect that
same lane at that same schedule. Its four values have odd parity,
so exactly one input pair has a different outcome from the other
three. Input polarities and an optional output inversion convert
this to any single distinguished input pair.

With P = 4 · 2ⁿ, set M = 2048P. The proof places the first
scheduled evaluation at P + 2 + s ticks after loading, with
M ≤ s < 2M. Every M ticks thereafter give the same four outputs.
These conservative bounds also give a finite search for the
word, offset and phase.

## Why a downstream site must mix

Start with two consecutive reference words four ticks apart, each
with both possible arithmetic bits. At offset 2 the two choices
within each word give exactly complementary streams. The other
word advances this stream by four ticks, up to complementation.
Its half-period P is divisible by eight. Offset 3 is the
[feedback NOR](TWIN_GATED_PARITY_WAVE_WAKE_NOR.md).

Suppose the four outputs eventually have even parity at offset 3.
Then the XOR between the two NOR histories for one word repeats
after four ticks. A shared low recurs, and the four ticks between
shared lows have just two possible forms.

* If the source is grouped in equal pairs, offset 7 computes on
  two consecutive pair symbols. Even parity at 7 would force the
  source to repeat every eight ticks.
* Otherwise the source comes in blocks `a, !a, a, a`. A
  [finite kernel check](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixWide.lean)
  contracts the next nine lanes to sixteen states after three
  blocks. Following a high and two more blocks they hold a
  four-state encoding of two symbols. Offset 12 computes NAND on
  those symbols. Even parity at 12 again forces an eight-tick
  period.

Either period contradicts complementation after P ticks. Hence
one offset is nonlinear arbitrarily late. Walking between the
two lower words one bit at a time isolates a single changing
coordinate. Period doubling bounds then give the common schedule.

## Checks and limits

The deep AVX-512 replay used compact counts with rear 0 or 87.
Tap addresses were 30, 118 and 214124. At the loading tick 18447,
the sampled arithmetic region agreed across all four lower
words at fixed rear. At tick 51234, offset 3 of the last tap
gave `0001` on lower words 0 and 1 crossed with both arithmetic
bits, in that order. The same output recurred 32768 ticks later.
The replay also compared full consecutive windows of that length
at the three candidate offsets.

A separate synthetic test used all 256 possible eight-bit
half-period words in the local strip. The first mixing offset
was 3 in 208 cases, 7 in 32 and 12 in 16. These are conditional
tests of the local argument. They do not claim that every
synthetic word occurs on a full launch.

The changing lower bit is a logical input. Its receiver encoding
can differ in many physical cells. In contrast to the gate at
the join, this output is outside the receiver and starts free
of its information. Its repeated production does not yet give
programmable routing, fresh input on each round or a halt signal.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixPartition
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix --synthetic --deep
```
