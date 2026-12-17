# When is the second operand a queue tap?

At the Fuse read date the generated tape begins with **a b b**.
Site 31 is exactly the rank K+1 head tap and reads a. Site 29
reads the complement of b and feeds the same physical NAND.
These agreements hold on the ordinary encodings.

[Change only site 29](../../../Rule30/CouplerRankFuse.lean) on a diagnostic
copy. The [one-column observer](../reed/README.md) responds to the
new gate inputs through S+978. Now keep the original queue clock,
coordinate frame and parse test. What could this edited row mean
as a tape in that same queue?

| Tap coordinates at the read date | Necessary condition on any successful reparse |
|---|---|
| Rank K+2 at 29 | Any two-symbol prefix must start with a and flip b. |
| Rank K+2 at 30 and K+3 at 29 | Any two-symbol prefix stays a b. A third symbol must flip. |
| Any other placement | No successful reparse, even at another address. |

In all cases the edited copy excludes the entire original three-symbol
prefix. To reparse as the alternative Fuse payload, rank K+2 must be at
29. The theorem gives necessary conditions. It does not guarantee a
valid alternative parse even at that spacing.

## Why a discrepancy inside a gap is impossible

The moving binary clock reads an address and word by comparing a
finite band with a reference orbit. Agreement down to just above
rank r means agreement in the low r bits of the launch age.
Agreement including the tap itself forces one more digit and
therefore agreement through the entire gap above the next tap.

The [gap proof](../../../Rule30/CouplerRankGap.lean) applies to any such
clock and any discrepancy with unchanged cells strictly to its
east. The [shared residues](../../../Rule30/CouplerRankRead.lean) first
force the command address. The [digit identities](../../../Rule30/CouplerRankDigit.lean)
then give the [classification](../../../Rule30/CouplerRankSwitch.lean).
A discrepancy two cells below a head tap can only be at the next
tap or the tap after that.

## The spacing test is independent of the two operands

For [all four Fuse inputs](../../../Rule30/CouplerRankReference.lean) the
spacing class is fixed at each n. It can be determined from the
Flag reference at K alone. The two different physical strides, the
two input bits and the later choice of contact cannot alter it.

Here is the local reason. Let a head d toggle every T ticks in the
moving frame, with all cells strictly east returning. A change
at d−1 affects d−2 through an XOR difference whose increment is
the complement of the current head value. After T ticks the head
value is inverted, so paired increments in the next T ticks
contribute one XOR per pair. At even T these contributions cancel.
The [parity proof](../../../Rule30/CouplerRankParity.lean) checks both
directions of that identity. To compare two different head bits,
first shift one orbit by T ticks to align the head. This yields
the [general spacing result](../../../Rule30/CouplerRankNear.lean).
[Translation, a later start and odd stride changes](../../../Rule30/CouplerRankMotion.lean)
preserve the relevant tap distances.

The two-cell scope is sharp. Two [verified clocks](../../../Rule30/CouplerRankSharp.lean)
of period 16 have the same material above site 10 and their rank-one
taps are both there. Their rank-two taps are at 4 and 7. Thus knowing
the suffix above the head alone cannot decide whether the next tap
is three cells away.

```sh
lake build Rule30.CouplerRankSharp
python3 -m unittest discover -s tests -p test_coupler_rank.py
```
