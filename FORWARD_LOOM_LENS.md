# A generated local mark reaches the stationary receiver

The two Ratio inputs have length 56u+28. Their sparse frames are
U^(3u) D U^u E and U^(2u) D U^(2u) E. They have no regular separator.
The first input reaches its first mark after an unbounded number
of generated sweeps. The second runs forever without a mark.

On both inputs a single Rule 30 orbit now has the following properties.

* At every nonempty Queue command through the positive first-mark
  index I, the moving head tap is the literal head. The two adjacent
  cells ending there are 01 in increasing site order exactly at
  command I of the first input. This includes every earlier generated
  command. The theorem also covers the second input's command I, which
  need not occur at the positive strobe.
* The positive 01 occurs at the stationary receiver's input pin.
  Its high cell drives the release. The 65-site fixed detector rings
  exactly once on the first input. It stays dark at every tick on the
  second. No moving observer is used to test the detector.
* Flipping the first marked tap at contact erases every high parse
  and suppresses the alarm. Flipping the corresponding cell of the
  second input causes an alarm. A separate one-site intervention
  one ordinary tick before release also reverses the outcome.

Import `Rule30.ForwardLoomLensReference`. The general clock lemmas
are in `Rule30.ForwardLoom.Lens`. The application is in
`Rule30.SparseTag.Ratio.Lens` with u = n+1.

## Dilation preserves every legal output

Start with the Glass panel through slot I. Set the selected neighbor
to 0 at the designated phase and to 1 at other phases. This makes 01
the test for a marked high head. The raw table period P is 2^28.
A new strobe of M·P ordinary ticks, with M = 1 mod 16, preserves the
whole tap sequence and every legal head and flag. Indeed a launch at
address 3i is divisible by 2^(3i). Multiplying by M changes the date
by a multiple of 2^(3i+4), invisible to all three calibrated rays.
`stretch`, `table`, `tap` and `ready` prove these facts for every table.

Let J = 3I. The positive launch has absolute rank A. The negative
input sampled after the same number of strobes has rank A+G, where
G = 2^(84u)·4194288·(2^(42u)−1). Choose between these two multipliers.

| Reference head at A+G with M=1 | M |
| --- | --- |
| 0 | 1 |
| 1 | 1+2^(J−84u−3) |

The two choices differ by an odd multiple of the half-period of
tap(J+1) at A+G. They agree at A and at every legal calibrated
head. Thus the second input is low at the first input's strobe.
The calibration samples a fixed length-dependent reference, without
access to the actual input. `toggle`, `dark` and `pulse` prove it.

## What the installer and the reader know

The length determines the candidate first launch A, the reference
gap G, the rate M and the common guard. The input supplies its
ordinary launch rank. The prehistory below the receiver may depend
on earlier upper pairs. `fixed` uses a dummy release row, so this
inverse does not need the current tap. Both actual releases agree on
every lower site. For an arbitrary upper continuation at release,
`universal` proves the entire detector history depends on just the
pin. The neighboring zero at contact is fixed by the receiver pad.

The zero-age `reference` identifies the entire input from its physical
initial row via `parse`. `moving` proves exact positive waits on the
actual dilated clock. `ordinaryAt` describes the real moving sites.
`initialized` establishes positive-duration simulation and
`inseparable` rules out regular separators on the promise.

The location and time of every moving test are supplied by the
external Queue reader. The installer uses a closed first-mark date
for this promise. It does not search arbitrary future launches.
No claim is made that 01 is absent at unrelated locations or times,
that every previous local pair caused the final release, or that
the moving pairs are autonomous alarms. Universality remains open.

## Stationary timing

Write a = A − launch(0, positive input). At tick T = 2^28·M·a,
the receiver pin is at 1165 + 24732·(2T+1). The common script
has T protective pairs and one high test. Put
D = 1085 + 80163·(2T+1) + 4203·T. At T+D+612, site 612 carries
the pin. At T+D+1224 the stationary detector sees the only report
on the positive input. See `geometry`, `route`, `matched` and
`markedVeto`. On the negative input the positive strobe has no
complete nonempty parse at any address.

`forward_loom_lens.py` gives the symbolic geometries and a
calibrator for small panels. The tests evolve a concrete generated
example at both rates. Materializing the full sparse-tag panel is
prohibitively expensive. The unbounded proofs use the Lean kernel.
