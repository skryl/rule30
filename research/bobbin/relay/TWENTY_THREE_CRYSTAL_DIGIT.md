# Computing with selected digits of a live count

A fixed Rule 30 panel extracts one of the two lowest bits of an arbitrary
unary count, while retaining the quotient on a slower clock. A second
panel combines it with the next bit by any two-input Boolean function.
An AND/OR switch uses **one physical input cell** even after preparing
both panels for use on the same run.

## Signal and interface

The ray numbered `n` passes through site `t−n` at tick `t`. At a cut
`n`, a trit records 2 when ray `n−1` is high, and otherwise the bit
on ray `n−2`. Write strings in time order. The periods and marker are

```
Q   200212201220
T   201221200212221212222021212212122121221202021222
F   20020201222121222012201220
```

The incoming promise `Q^m F` is available from the ordinary `Running`
interface for either initial marker polarity via `Reset.convert`. That
conversion costs 354 rays and 240 ticks. Everything farther west is
recovered exactly. The selected first stage then applies to every
natural `m`, including all four residues modulo four.

| Selector | Surviving bit b | Width W | Ticks D |
| --- | --- | ---: | ---: |
| low | bit 0 of m | 783 | 498 |
| high | bit 1 of m | 759 | 486 |

Put `i = floor(m/4)`. After D ticks, at cut `n+W` relative to the
fenced input, the output has `i` full copies of T followed by one of

```
b=0    T T 1
b=1    T T[:47] 1
```

This is a prefix guarantee. The unknown continuation is unrestricted.
A prepared suffix of the panel becomes an arbitrary requested tape at
the new cut. One choice is the periodic Crystal relay. Each copy moves
the cut by 82 rays in 54 more ticks and preserves the quotient and bit.
At each copy and every `j ≤ i`, the raw cell one ray before the cut
at relative tick `48j+95` is high iff `j<i` or `b=0`.

## Programming the second read

Alternatively, install a 20-ray gate at the output cut. Grouping the
clock into pairs produces a 96-tick repeating prefix of length
`floor(m/8)` periods. The gate reads the remaining phase `p = i mod 2`
and b. All sixteen functions share an output position and date. Number
a truth table by its four bits, most significant first, indexed by
`(p,b) = 00,01,10,11`. Table 1 is AND and table 7 is OR.

For the concrete finite seed in `Gate.physical`, the ordinary incoming
count is at ray `16+56m`. The patch covers sites from `−r` through
zero, with zero exteriors. The reported bit is at site `t−r` with

```
r = 16 + 56m + 354 + W + 19
t = 240 + D + 48 floor(m/4) + 108
```

Changing **only** site `1−r` from zero to one changes the installed
operation from OR to AND. For physical input a this computes
`majority(p,b,!a)`. This one-cell fact concerns the entire initial
row, including the inverse preparation of the western panels. The
first two arguments come from the generated count.

The read date still depends on the quotient. The 96-tick prefix is a
physical carrier, but reuse of its quotient as another independently
writable Q register remains open. The construction supplies neither an
unscheduled detector nor a proof of universality.

## Checking the construction

The relevant module prefix is
`Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigit`.

* `Low0` through `High3` certify all selector and residue combinations.
* `Route` proves `launch`, `relay`, and `report` for arbitrary counts.
* `Gate` and `GateRun` prove `Gate.carry` and `Gate.run` for every table.
* `Application` proves the finite-support seed, the physical observation
  and its version with arbitrary western continuation.
* `Pin` and `PinWire` certify the raw layout, including `Pin.one` and
  `Pin.vote` for the independent selector bit.

Run the actual cellular automaton, using the accelerated backend when
available, from the repository root.

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal_digit 37 --which 1
python -m unittest discover -s tests/python/bobbin -p '*crystal_digit.py'
```
