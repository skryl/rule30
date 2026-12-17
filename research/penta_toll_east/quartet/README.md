# Four-way eastern admission on the Toll clock

[Quartet](../../../Rule30/PentaTollEastQuartetTurn.lean) writes two literal result bits
into the stationary Toll packet. All four outcomes come from one
three-site prefix in the east. The entering register can be completely
erased before the prefix arrives. The previous
[binary receiver](../overview/README.md) and all standard cards remain usable
on the same 69,537-tick schedule.

## What the physical receiver does

Measure time from the start of any Quartet turn. At tick 10,205 the
low command has already set the front to state 2 regardless of the old
packet. At tick 69,106 the installed face occupies sites −260 through
165. Sites 166 and 167 hold `01`. At tick 69,108 the three eastward
sites 168, 169 and 170 hold a raw prefix. Read physical sites in increasing
order. A star means the result is independent of that site.

| Raw prefix | Packet at tick 69,537 | Site 5 | Site 4 |
|---|---:|---:|---:|
| `001` | 0 | 0 | 0 |
| `01*` | 1 | 1 | 0 |
| `1**` | 2 | 0 | 1 |
| `000` | 3 | 1 | 1 |

The packet occupies sites 0 through 7. Its value is the site-5 bit plus
twice the site-4 bit. The four labels have different prefix lengths,
so a full four-way range alone does not imply equal probabilities.

[The fence proof](../../../Rule30/PentaTollEastQuartetFence.lean) checks that a
fourth stock site survives through tick nine of a ten-tick rightward
leg for every possible continuation. This allows the receiver to choose
425 sites of its 426-site face. The final stock site stays fixed.
[The prefix proof](../../../Rule30/PentaTollEastQuartetPin.lean) starts with only
the face and `01`. It treats all later cells as unrestricted. After
the first two ticks the four prefix lengths are 3, 3, 2 and 1 for
`000`, `001`, `01*` and `1**` respectively. The 312 remaining
receiver ticks share a common western pair trace. One landing sequence,
55689 followed by eight copies of 140453, produces the four packets.

[Quartet.listening](../../../Rule30/PentaTollEastQuartetStream.lean) checks
the result at every enabled turn on a single Rule 30 orbit. A program
uses `none` for Quartet or `some card` for an existing Toll card.
[Quartet.built](../../../Rule30/PentaTollEastQuartetPeriod.lean) and
`Quartet.recurrent` supply the common periodic western background and
blank eastern background for ultimately repeating schedules. All
finite eastern input words share those backgrounds. The reader does
not drive the turn or supply any input during execution.

## Four unedited runs differing at only two initial sites

```sh
python -m research penta_toll_east_quartet
python -m research penta_toll_east_quartet --compare
python -m research penta_toll_east_quartet --turns 3
python -m unittest discover -s tests -p test_penta_toll_east_quartet.py -v
```

The [raw replay](penta_toll_east_quartet.py) starts every ordinary example
in packet 0. The eastern word on sites 8 through 27 starts as
`11111110111110101111`. Set site 8 to the low input bit and site 25
to the high bit. All other cells stay identical between the four runs.
The finite western preload covers the full causal cone for the requested
number of turns. The AVX runner finds `001`, `010`, `111` and `000`
for inputs 0 through 3, so the first return copies both chosen bits
to sites 5 and 4. Starting with `000`, flipping only site 168, 169 or
170 at tick 69,108 changes the returned packet to 2, 1 or 0 respectively.
The flips are separate diagnostics.

Lean proves the prefix-to-packet law and arbitrary turn composition.
The two chosen initial sites and the diagnostic flips are finite
replay witnesses. Later turns can read different raw prefixes. We
have no proof that these turns carry an arbitrary stream of independent
payloads, or that a cyclic-tag halt supplies any distinguished prefix.
