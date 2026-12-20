# Dividing a generated queue in Rule 30

The [first weighted bank](quotient_delay.md) uses 3060 ticks per unit.
The fine bank uses **34 ticks per unit**. A 164-cell receiver separates
one low bit from the remaining unbounded value. The pulse leaves a
known idle cycle at the first contact, with the bit in one raw cell
and the quotient in the contact time. All of these events occur on
one forward Rule 30 orbit.

## Constructing the row

A bank consists of one NAND input, one sample, an arbitrary number
of repeated sections and a closing sample and set panel. Each
repeated section is two samples and an inverting panel. It preserves
the bit while accumulating 4613 ticks on a 1 or 4647 on a 0, in
coordinates referenced to the sample mark. It occupies 6177 sites.
A unit of the old construction took 90 such sections. The fixed costs
and alignment padding differ between the designs.

Let `K` be the sum of all weights, `D` the sum of weights on 0 bits,
and `n` the number of input positions. The row geometry and earliest
arrival are independent of all inputs.

```text
padding       = 29 (2759 + 6467 n + 4613 K) mod 68
m             = n + padding
bank width    = 8649 m + 6177 K
68 A          = 2759 + 6467 m + 4613 K
arrival       = 68 A + 34 D
first contact = 146 + 68 (A + floor(D / 2))
```

With the seam initially at site 0, the bank starts at site 1194. Its
western neighbor is a sampling section occupying sites 0 through
1193. Another 2521 sites east of the bank contain the launcher.
Sites −164 through −1 are the same physical divider on every input.
Both exterior tails can be all zeros.

The first high pulse arrives at physical site `arrival`. At time
`t = first contact` the 14 cells starting at physical site `t−164`
are `0x2690 + 256 (D mod 2)`, packed west first. Site `t−156` is the
remainder. For the same quotient and opposite remainders the two
14-cell words differ in exactly that cell.

## An arbitrary mixed queue

Consider the cyclic tag program with appendants `1` and `0`. Its input
has successive pairs `b, NOT b`. A pair contributes precisely `b` to
the next generation. The physical encoding gives each independent
`b` one slot of weight `2^i`, where `i` starts at 0. The installed NAND
plate encodes the complement, so the delay represents the generated
queue in little-endian order without holes. Only one data plate per
pair is required. Each plate is read once by the moving control.

For example, the pairs `10 01 10` produce `101`. The pulse arrives
at tick 384438. The divider leaves its idle cycle at tick 384550
and physical site 384394 is high. The remaining delay above the
public baseline is two 68-tick units, encoding the tail `01` in
least-significant-bit-first order. The known tail length distinguishes
trailing zeros.

The divider itself produces the separated pulse and raw remainder.
Computing a list of bits from a timestamp is a mathematical reader.
In particular, the source rule calls for appending `1` if the exposed
bit was high. The division theorem alone does **not** put that
appendant into the carried tail. A reusable physical rewrite and an
iterable next pulse are still needed. The two-command source here
exercises arbitrary queue contents and has no universality claim.

## Replay and proof

```sh
make orbit_fast
python -m research.track.spool.quotient_pace 101 --run
python -m unittest tests.python.track.test_track_spool_quotient_pace
```

The Python runner builds the complete initial row. It replays every
tick through the divider using the accelerated backend when available.
The tests cover all 16 four-bit words and separately alter a single
generated mark before a charge. That edit shifts the final contact by
68 ticks and reproduces the later marks of the corresponding alternate
input. The edit is a diagnostic. Normal operation makes no changes to
the run.

The Lean modules have the prefix `TrackSpoolQuotientDelayPace`.

| Module suffix | What to check |
| --- | --- |
| Base module, `Line` | One half-job, arbitrary weights, three live marks per data position |
| `Signal` | Closed timing formula, phase-30 high arrival and arbitrary western continuation |
| `Half` | First departure, quotient pulse and remainder via `LampStopOctaveHalf` |
| `Dense` | Cyclic tag pair sweep, data-independent weights and baseline, raw head and complete tail |
