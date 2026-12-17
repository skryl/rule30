# One cyclic tag program for programmed marks and permanent silence

The [22-cell installation](../seven_duet/README.md) computes any
Boolean function of two literal inputs a and b. A stationary detector
tests 01 at sites 0 and 1 from tick zero onward. With N transits, a
positive answer first appears at tick **775+70N**. A negative answer
leaves the detector silent forever.

One fixed **3384-phase binary cyclic tag program** now covers both
outcomes for every N and every one of the 16 truth tables. It reaches
its marked instruction exactly on the positives. On the negatives it
runs forever without emptying its tape. In both cases it executes the
[14 ordered active instructions per transit](../seven_order/README.md)
after the original tape has been consumed and before any mark.
These instructions carry the same generated operands in the same
phases for all choices of the terminal selector. Other steps and the
absolute times of these instructions may depend on that selector.

The program simulates the physical evolution. This gives a restricted
family of cyclic tag instances sharing a direct physical encoding.
Translating an arbitrary cyclic tag program to a Rule 30 row remains
open.

## Encoding an entire patch

The correspondence applies more generally to any row with

* an alternating exterior at and to the left of −L, with a 1 at −L
  and L ≥ 2,
* the [period-15 wall](../seven_edge/README.md) to the right of 15R,
  for any R ≥ 0.

At physical tick d, data position d+i stores physical site i−L.
A data digit has one physical bit and one tag. An isolated tag marks
site −L. The two adjacent tags mark sites 0 and 1. The isolated tag
forces the missing left neighbor to zero, as the alternating exterior
requires at every tick. Only the adjacent tags can request a mark.
The scanner tests their two physical bits for 01. The scanner grows
the data by 16 digits per tick, with new values supplied by the known
periodic exterior outside the light cone.

For programmed inputs, L = 6 × (776+70N) and R = N+71. The terminal
selector determines the prepared left side. Changing a and b changes
only the data digits at **L+107+15N** and **L+120+15N** of the initial
frame. The source tape is the fixed binary encoding of this frame.
Preparing it requires no evolution and no answer bit.

The source uses a large clock. Write k = bit_length(L+15R+16)+d.
For an untagged physical site j > 1 in the current frame, the active
instruction occurs this many binary steps after the frame starts

```
8460 × 2^k + 3384 × (d+L+j+1) + selected_phase
```

The phase is 27 + 58 × (d mod 7) + 15 × (physical bit). With clock
length C = 2 × 2^k, at least C(C−2) binary steps separate consecutive
frames. The program therefore has enormous overhead. The proof
establishes the unbounded correspondence without enumerating all
binary steps of a programmed installation.

## Verification

Import `Rule30.CompassBellApertureSevenAnchorOrder`. In
`Rule30.Watched.Control.Seven.Edge.Anchor`, the main statements are
`exact` for arbitrary supported rows, `binaryTape` for direct input
encoding, `controls` for all programmed outcomes, `phaseOfHead` for
the ordered active instructions and `afterTape` for a lower bound on
every marked time when N is positive.

```sh
python3 -m research compass_bell_aperture_seven_anchor 001 --ticks 1 --literal
python3 -m research compass_bell_aperture_seven_anchor 00 --ticks 2 --literal
python3 -m research compass_bell_aperture_seven_anchor 11
python3 -m research compass_bell_aperture_seven_anchor 01
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_anchor.py'
```

Each short patch starts at site −1, with L = 2. Literal replay skips
only runs of zeroes in the binary tape. The default replay compresses
complete tokens. These examples mark at physical ticks 0, 1, 2 and
stay silent through the three tested ticks, respectively. The last
patch has an alternating exterior extending through site 0, so
`Edge.Closed.silent` proves silence at every later tick as well.
The Python function `installed(n, g, a, b)` constructs the programmed
row and source clock and data without simulating their outcomes.
