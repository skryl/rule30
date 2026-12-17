# A stationary Rule 30 population test

Watch sites −12 through 0 for the contiguous word `0010101101010`.
The detector checks every ordinary tick and works for every finite
binary word, including the empty word. Let n be the input length and
h the number of ones.

| Encoding | A hit occurs exactly when | First hit on a positive input |
| --- | --- | --- |
| `code k` | h < k | 1224 + 7140n + 1326h |
| `belowHalf` | 2h < n | 1224 + 7140n + 1326h |
| `nonzero` | 2h ≠ n | 1224 + 7140n² + 2652h(n−h) |

The [comparison proof](../../../Rule30/HiddenTileBalanceCode.lean) excludes
every tick on negative inputs. The [first hit proof](../../../Rule30/HiddenTileFirst.lean)
gives the exact times above. Further hits are possible. For example,
with strict minority and `10000`, the first two hits are 38250 and
39734. No clock, moving observer or forced boundary is used to report
an event.

## What the encoder computes

For fixed n and k every input bit selects one of two literal words
of length 8280. The data are read from east to west. Number them from
zero and put d = 90 + 1140n. Slot q occupies the half-open interval
[d−8280(q+1), d−8280q). The [placement proof](../../../Rule30/HiddenTilePacket.lean)
shows that changing one bit replaces just that interval. Outside all
slots the row depends only on n and k.

Strict minority sets k = ⌈n/2⌉. For unequal populations the encoder
first expands n bits to n² ordered pair bits. Slot rn+c gets the XOR
of source bits r and c, including the all-zero diagonal. Use n² in
the formula for d and set k = ⌈n²/2⌉. These XORs are computed **at
installation**. No count or comparison of the populations is needed.
The number of differing ordered pairs is 2h(n−h), so

~~~text
n² − 2 · 2h(n−h) = (n−2h)².
~~~

[Balance.unequal](../../../Rule30/HiddenTileUnequal.lean) derives the event
test. [Balance.pairPacket and Balance.pairFixed](../../../Rule30/HiddenTilePacket.lean)
certify the XOR at each slot and the common exterior. The expansion
is quadratic in both row length and elapsed Rule 30 ticks. Computing
the timing stripe by direct inversion takes quadratic work in its
own length, hence quartic work in the original length for this mode.

## How a pulse adds the count

In the moving coordinate j = x−t the local update is
`a[j] XOR (a[j+1] OR a[j+2])`. This is a change of coordinates
for the proof. The replay uses ordinary Rule 30 light cones.

Three [period-17 segments](../../../Rule30/HiddenTilePace.lean) transmit the
same two-bit clock, with a phase offset at the opposite end. When a
pulse reaches one segment it comes out after the following delay.

| Segment | Sites | Delay | Offset modulo 17 |
| --- | ---: | ---: | ---: |
| S | 54 | 48 | 3 |
| M | 78 | 68 | 0 |
| L | 102 | 87 | 15 |

Delay plus offset is a multiple of 17 in every case. The
[finite certificates](../../../Rule30/HiddenTilePaceCheck.lean) track a common
set of 235 possible prefixes at the crossing points. A certificate
branch splits on both possibilities for each unspecified bit that
it needs. The [transition proof](../../../Rule30/HiddenTilePaceHot.lean)
returns the pulse to the same set while the next piece has returned
to phase zero. [Cold.next](../../../Rule30/HiddenTilePaceCold.lean) and the
[travel lemma](../../../Rule30/HiddenTilePaceSlice.lean) preserve the unused
suffix on an arbitrary path.

In traversal order the [two packets](../../../Rule30/HiddenTilePacePulse.lean)
are S⁴L⁶ and S¹²ML. Both have width 828 and zero net phase offset.
The delays are 714 and 731. Ten copies per bit give a delay of
7140 for a zero and 7310 for a one. A single changed cell at d+89
starts a pulse. Its entry at d takes 68 ticks. After all n bits
the elapsed time is 68 + 7140n + 170h and the physical position of
the pulse is 158 + 170h.

[Balance.rearm and Balance.departure](../../../Rule30/HiddenTileTraversal.lean)
also describe every intermediate packet boundary. After i bits
containing a ones, the marker reappears at ray d−8280i at tick
68 + 7140i + 170a. All unconsumed blocks then have their literal
initial contents in moving coordinates. The first bit of this ray
follows the idle clock until exactly nine ticks after that crossing,
when it differs for the first time.

After the data, 17k ordinary M segments give the pulse room to
travel. Each moves it ten physical sites west in 68 ticks. If h < k,
exactly 17(h+1) of them bring its 13-site prefix to −12 through 0.
This gives the [acceptance time](../../../Rule30/HiddenTileBalanceCapture.lean).
The [idle-word proof](../../../Rule30/HiddenTilePaceGap.lean) excludes that
prefix inside any idle segment or across any idle join. Only the last
nine ordinary segments can approach the detector closely enough to
require an extra check. The first twelve sites of the detector rule
out all those earlier contacts.

## The cutoff on negative inputs

Let T = 68 + 7140n + 1326k. The [finite installation](../../../Rule30/HiddenTileBalance.lean)
runs from −4T−8 to d+233 inclusive, between tails of periods 2 and
26. Below ray −T the installer inverts a timing stripe against the
period-17 clock. Its initial contact pattern is fixed independently
of every input label. The stripe is then left to evolve on its own.

For h ≥ k the detector stays in idle material through tick T−12.
For the next eleven ticks the portion still in that material
already precludes the marker. At T a stationary alternating region
reaches site −7, which remains one forever. The marker requires zero
there. This establishes unbounded silence with a finite initial
patch.

The construction decides a population predicate. It gives a finite
length-dependent deadline, with a data-dependent first hit. It does
not establish an unbounded queue simulation or recognize general
cyclic tag halting.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_balance 10000
python3 -m research hidden_tile_balance 01 --threshold 2
python3 -m research hidden_tile_balance 0110 --unequal
python3 -m research hidden_tile_balance 0111 --unequal
python3 -m unittest discover -s tests -p 'test_hidden_tile_balance.py'
~~~

[The Python implementation](hidden_tile_balance.py) has a direct
inverse and an optional [twelve-bit accelerator](../../../native/hidden_tile_pin.cpp).
The accelerator receives just T and seventeen clock pairs. The
report lists every hit through T+68 by default. Tests compare the
accelerated and direct initial rows, check literal packet replacement,
and replay an unpacked cone independently on small input cases.
