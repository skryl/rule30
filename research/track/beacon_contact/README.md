# A stationary alarm for one four-label Script program

The same [eight-rule comparator](../beacon_phase/README.md) that defeats
periodic tests of the usual moving rows has a different physical
installation with an all-tick alarm. Watch the fixed 22 sites from
−10 through 11. **Report when they contain `0010101101010`.**
For every pair of natural numbers X and Y as initial registers,
this reports exactly when the corresponding Script tape exhausts.
The program stops on X < Y and loops otherwise.

[Shuffle.ordinary](../../../Rule30/TrackBeaconContact.lean) covers the
literal compiler outputs. [Shuffle.intrinsic](../../../Rule30/TrackBeaconContact.lean)
also covers arbitrary shuffles and neutral padding. There is one
ordinary Rule 30 run on a finite patch between fixed periodic tails.

**Scope.** This is a specialized physical comparison. The two
selected initial command bits per frame repeat in the first
generated tape. The proof identifies them with individual cells
at a later pulse crossing. It does not simulate all intervening
commands in Rule 30, feed a general moving Queue into the detector,
or implement arbitrary programs. The comparison has a finite deadline
depending on input length. General intrinsic halting remains open.

## Which bits are wired

The program decrements Y and X alternately. Failure of the first
decrement loops. Failure of the second halts. Its registers are
encoded by 2ˣ X tokens and 2ʸ Y tokens in each bank. Keep the first
X and last Y fixed. The remaining slots may occur in any order,
with arbitrary additional neutral slots. Repeat the same order in
the second bank. [Shuffle](../../../Rule30/TrackBeaconShuffle.lean) proves
the controller simulation on all these inputs.

Each variable slot has raw width W = 8 times the sum of the common
program length and 65536. The surrounding tape length F is constant
for the chosen four instructions. Therefore the installer gets the
number of slots as (raw length − F)/(2W). Start just after the first
X and wire offsets 57 and 80 of each first-bank slot, counting from
zero. Use one literal 828-site [pace packet](../../hidden_tile/balance/README.md)
per bit.

| Slot | Wired bits | Contribution above one high |
| --- | --- | --- |
| X | 11 | +1 |
| Y | 00 | −1 |
| Neutral | 01 | 0 |

[Markers](../../../Rule30/TrackBeaconMarkers.lean) proves that the common
program begins with a high and six lows. The three placements of
this program within a frame therefore give precisely those pairs.
[Projection](../../../Rule30/TrackBeaconProjection.lean) proves the extraction
directly on raw tapes. Neither register value, population nor source
execution enters this installer. At fixed length each packet depends
on one raw bit. The pair distinguishes all three slot types.

[Balance](../../../Rule30/TrackBeaconBalance.lean) also gives a second version
using the original 8280-site blocks and just the single window from
−12 to 0. It has an exact first-hit formula.

## One packet per bit

Let n be the length of the selected bit string, k = n/2, H its
number of highs. Put M = 72n + 2k + 18 and T = 54 + 714n + 17k + 68M.
A pulse starts at moving coordinate L = −T + 2 + 78M + 828n.
At bit i with r earlier highs, the contact is at tick
t = 683 + 714i + 17r and physical site L − 828i − 705 + t.

* [Copies](../../../Rule30/TrackBeaconContact.lean) equates this cell with
  the head at the corresponding raw command q, and again at the
  generated command at raw length + 12 floor(q/8) + 2 + q mod 8.
  This is the bit inside the record appended on the first pass.
  The actual contact date depends on the preceding packet choices.
* Every high adds 17 ticks. After the last data packet the pulse
  traverses M ordinary 78-site segments. Each costs 68 ticks and
  moves the pulse ten physical sites west. On H < k, one of these
  crossings puts the marker in the window. The first possible
  report is after every data contact. See
  [CatchLine](../../../Rule30/TrackBeaconCatchLine.lean).
* When H ≥ k, the initial carrier persists at the window until
  the final stripe comes in. [Window](../../../Rule30/TrackBeaconWindow.lean)
  excludes all early aliases, including the partial windows.
  At T a stationary alternating region reaches site −1.
  [Stripe](../../../Rule30/TrackBeaconStripe.lean) proves silence forever.
* On a tie, clear **any one** reached high at its contact. The
  pulse saves 17 ticks. At T−3 the marker begins at site −1.
  This is a separate single-cell diagnostic. The ordinary run
  remains silent. See [Release](../../../Rule30/TrackBeaconRelease.lean).

## Replay

Use X and Y for variable slots and a dot for a neutral. The two
fixed end tokens are implicit. A legal register has one more than
its displayed token count equal to a power of two.

~~~sh
make hidden_tile_pin orbit_fast
python -m research track_beacon_contact Y
python -m research track_beacon_contact X
python -m research track_beacon_contact YX
python -m research track_beacon_contact YX --edit 2
python -m research track_beacon_contact .YYXY
python -m unittest discover -s tests -p test_track_beacon_contact.py
lake build Rule30.TrackBeaconContact
~~~

The first two examples have the same length. Y reports at 12648
and X stays silent. YX stays silent, but clearing either reached
high produces a report at 24021. The neutral example first reports
at 58055. The replay reads the two command positions by random
access to the Script layout and evolves the exact Rule 30 cone.
All-tick guarantees and the correspondence with later commands
are proved in Lean.
