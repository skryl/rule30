# A moving register, two clock tests and a stationary alarm

Two commands select an increment, a decrement or a hold on a two-bit
register. The same Rule 30 orbit writes their conjunction into a third
operand by XOR. A detector at sites 0 through 4 asks for five zeros
at any time. It never fires on the one excluded input.

## Literal launch

Let d be the sign bit (1 for increment), q the enable and c the target.
Let A = d AND q. For k ≥ 0 take T = 90956 + 140509184k and p = −T−1.
The [35-site block](../../../Rule30/SuccinctWestCubeCounterTriple.lean)
at sites p through p+34, in increasing order from its least significant
bit, is

```text
0x195f5b800 XOR c XOR (0x700 · d) XOR (0x1000 · q).
```

The target occurs at p, d at p+8 through p+10, and NOT q at p+12.
[All other initial cells](../../../Rule30/SuccinctWestCubeCounterTripleLaunch.lean)
are independent of the inputs. Immediately after the block repeat

```text
0011010110011101100011101010010110101010110100001111010101111011101
```

to the east. The far west alternates, high at even coordinates.
The intervening 3T cells carry a common guard described below.

## What happens on the line

[Both tests](../../../Rule30/SuccinctWestCubeCounterTripleLink.lean)
use the same [moving-pair clock](../../../Rule30/GridRevisitMajorityHigherScanBreak.lean).
On an ordinary step the next pair, one place to the west, is 01
after 00 and 00 otherwise.

* At T−60348 begin at site −60331 and move one site west per tick.
  The pairs read 10, 00, 01, (q,0). Only the last step can break,
  and it breaks exactly when q is high.
* At T−1 the pair at +1 is (1, NOT A). At T the pair at zero is
  (A,A). This step breaks exactly when A is high. No prior run of
  ordinary steps is assumed for this second test.
* At T site −1 is c and **all five** sites 0 through 4 are A.
  The [ordinary local update](../../../Rule30/SuccinctWestCubeCounterTripleRead.lean)
  therefore writes c XOR A to site zero at T+1.
* At T+457908 the signed register, which started at zero, is at
  anchor 457919. It holds 1 if both commands are high, 3 if only q
  is high, and 0 otherwise. The two bits occupy the fifth and sixth
  sites west of the anchor, low bit first.

| Product A | Target c | First five zeros at 0 through 4 | Site zero at T+1 |
|---|---|---|---|
| 0 | either | T | c |
| 1 | 1 | T+1 | 0 |
| 1 | 0 | never | 1 |

The [first-arrival and all-time rejection proofs](../../../Rule30/SuccinctWestCubeCounterTripleAlarm.lean)
do not inspect a time stamp inside the detector. Later firings on
accepted assignments are allowed. A detector occurrence leaves the
automaton running. The readouts of the moving register are external.

## Why a common guard suffices

The launch with (d,q,c) = (1,1,0) is the only rejected one. Run the
fixed reference block with its periodic eastern continuation. For
0 ≤ t < T record the two cells at p+t and p+t+1. They are independent
of the western continuation by finite propagation. Use just this
reference trace and the [western inverse](../../../Rule30/HiddenTileRestartInverse.lean)
to specify the initial strip from −4T−1 through −T−2 so that at T
the half-line strictly west of −1 is alternating on rejection.
The actual values at −1 and 0 then complete the stripe. This
[pins zero high](../../../Rule30/SuccinctWestDockQuiet.lean) indefinitely.
For every assignment the first possible alarm at T or T+1, and the
moving computation, need no hypothesis on this initial strip.

The explicit exceptional interval has **3T+35** sites, including the
guard. The two background periods have lengths 2 and 67 with fixed
absolute phases. The construction has a fixed procedure and O(log(k+2))
parameter bits. Printing the strip from the trace takes O(T²) elementary
cell operations and O(T) working bits by a direct inverse scan. A binary
delay index can therefore require exponentially many printed sites.
No compact repetition grammar or small-depth compiler for these guard
bits is asserted. The large return spacing is a sufficient period.

## The register underneath the tests

Start with the easternmost 23 rays of the [four-input packet](CUBE.md),
with anchor o at the first of these. The ray at o starts at NOT q.
The 23 rays and the periodic eastern supply return in the frame moving
one site east per tick after 137216 ticks. The western continuation is
arbitrary.

1. Write m = r+2s at sites o−1 and o−2. After n returns, the
   [two-ray register](../../../Rule30/SuccinctWestCubeCounterRun.lean)
   holds m+n(g+2h) modulo four. Here g is the indicator of
   (u,v,e) = (0,1,0), and h holds when u AND NOT v or when
   u = v, e = 0 and q = 1. This covers all 64 launches.
2. Fix (u,v,e) = (0,1,0) and allow six extra rays. The
   [128-case return law](../../../Rule30/SuccinctWestCubeCounterSixRun.lean)
   restores the nearest four bits after four returns. For q low the
   top pair receives an XOR mask. For q high it rotates by ±1.
   The mask or direction depends on the lower four. Placing
   (1,d,d,d,b₀,b₁) at o−1 through o−6 selects
   [b ↦ b + (2d−1)q modulo four](../../../Rule30/SuccinctWestCubeCounterShift.lean)
   every 548864 ticks for any b = b₀+2b₁. Appending an ordinary
   third counter bit to step 1 fails. For instance, the first three
   bits 001 become 110 after one return, in high-to-low notation.
3. At tick 30611 the [clock output](../../../Rule30/SuccinctWestCubeCounterBeat.lean)
   is the only q-dependent site from o−6+30611 east. Any row matching
   the other sites already suffices for the
   [subsequent signed operation](../../../Rule30/SuccinctWestCubeCounterClean.lean).
   The input bit at this phase may be either value.
4. Four signed operations restore the full 29-site block. Each
   [additional western ray](../../../Rule30/SuccinctWestCubeCounterSpan.lean)
   costs at most one doubling by preservation of the rightmost
   discrepancy. Six such rays give the advertised 140509184-tick
   period of the 35-site block. This argument protects arbitrary
   finite additional width at exponential period cost. It provides
   no addressing mechanism for arbitrary registers.

Two related checks isolate specific parts. For d=1 and b=3 a shorter
[29-site receiver](../../../Rule30/SuccinctWestCubeCounterAlarm.lean)
reports q directly 382 ticks after the first clock. Its only reference
is the disabled increment. It uses T = 30993 + 548864k, 3T guard
cells and a block beginning at −T−6. Changing the hardwired bit at
offset 2 of the 35-site packet to one instead gives a
[shorter product test](../../../Rule30/SuccinctWestCubeCounterProductRead.lean)
at tick 30670 when the block begins at −30671. The target at the
following tick is (NOT c) XOR A.

## Replay and scope

With `orbit_fast` and `preload_fast` built, replay all eight launches
at k = 0 and the companion checks. The deep option also covers the
64 two-ray returns and subsequent signed operations on the original
orbits.

```sh
python -m research.general.complexity.cube_counter --backend avx512 --deep
python -m research.general.complexity.cube_counter --backend avx2 --deep
```

The clock tests are finite instances of the Grid predicate. The
original weighted oscillator of unbounded valuation remains separate.
The operations repeat with a fixed command. These constructions do
not supply an unbounded programmable register hierarchy, L-hardness,
or a universality proof.
