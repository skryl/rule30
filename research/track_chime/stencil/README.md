# Three adjacent Rule 30 cells distinguish zero, one and empty

At a selected command, read three ordinary Rule 30 cells at one tick,
in increasing site order. The same table works at **every command
number**, for any cyclic program and tape, including generated data.

| Three adjacent cells | Equivalent pair of samples | Command |
| --- | --- | --- |
| 000 | 00 | One |
| 100 | 11 | Zero |
| Any other triple | 01 or 10 | Empty |

The two samples are the western cell now and the cell one site east
one tick later. Rule 30 XORs the western bit with the OR of the two
others. A change therefore detects empty. On a live command either
sample alone gives the complement of the head bit.

**Only the readout is local.** Choosing the right command, time and
position remains external. These triples occur at unrelated locations
on the same orbit, even in nonhalting runs. The theorem gives a unique
selected empty contact iff the source halts. A self-selecting physical
alarm at a fixed site remains open.

## A complete example

Start with rule 0 and tape 1 on the [finite binary seed](../flights/README.md).
The first command writes a zero. The second reads that generated bit.

| Command | Launch | Raw tick | Sites | Raw pattern | Result |
| ---: | ---: | ---: | --- | --- | --- |
| 0 | 0 | 4 | 16–18 | 000 | One |
| 1 | 44 | 76 | 84–86 | 100 | Zero |
| 2 | 60 | 316 | 315–317 | 010 | Empty |

With rule 1 and exactly the same starting row the second launch is
28. Its three cells at tick 60, sites 68–70, are 000. That run keeps
writing ones. The 010 at tick 316 still exists but is never selected.

## Where to look

Let i be the command number, n its launch and F = 8ⁱ. The launch is
the appointment in the [online reader](../online/README.md). The
following two calibration values depend on i alone.

1. On the reference singleton orbit start with one high at site 15.
   Count cells west from the moving eastern tip. Let d be the first
   depth whose bit at age 2F differs from the initial row in this
   moving frame.
2. Write p(t) for the raw bit on that ray at age t. Take the least
   θ below 4F with p(θ) = p(θ+1) = 0 and p(θ+F) different from
   p(θ+F+1).

On the actual run read sites a, a+1 and a+2 where

```
T = n + 4F + θ
a = T + 15 − d
```

The extra 4F preserves the local pattern and separates the contacts.
Every site of the next triple lies in the ordinary future light cone
of **each** site of this triple. The second sample in the diagonal
version can also reach the next contact. These are geometric bounds.
They do not supply a Rule 30 wire.

## Why this works at arbitrary depth

The moving-frame state at age 2F disagrees with the initial row at
d and agrees everywhere east of it. The first difference travels east
one site per tick under Rule 30. Thus p(t+2F) is the complement of p(t)
for all t. In particular p repeats after 4F.

Record whether p changes on each step. This change sequence repeats
after 2F. It cannot repeat after F, since two identical blocks of F
changes would return p to its starting bit. Some t below F must have
different change flags at t and t+F. If needed, add F so that the first
flag is off. Add 2F if needed to make the current bit zero. This gives
a valid phase strictly below 4F by inspecting just one reference ray.

At launch the absolute age of the seeded singleton is
F × (1 + D(current word)), where D uses octal digits 3 for one and
5 for zero, with the head least significant. A one gives age zero
modulo 4F, a zero gives 2F, and empty gives F. The phase condition
and complement law therefore give exactly the decoder table.

## Calibration data

The least phase is zero at every station tested through i = 11.
The proof allows a nonzero phase. In particular, a generally valid
decoder tests both eastern cells for empty.

| i | d | Empty triple | i | d | Empty triple |
| ---: | ---: | --- | ---: | ---: | --- |
| 0 | 3 | 011 | 6 | 49 | 010 |
| 1 | 7 | 110 | 7 | 55 | 010 |
| 2 | 16 | 010 | 8 | 63 | 110 |
| 3 | 27 | 011 | 9 | 69 | 110 |
| 4 | 36 | 111 | 10 | 74 | 111 |
| 5 | 41 | 111 | 11 | 80 | 010 |

## Verification

```sh
make orbit_fast
python -m research track_chime_stencil
python -m research track_chime_stencil --stations 7
python -m unittest discover -s tests -p test_track_chime_stencil.py
lake build Rule30.TrackChimeFrostFlightStencilResult
```

The [phase finder](../../../native/track_chime_stencil.cpp) advances the exact first
128 rays and rejects deeper searches. The work grows exponentially
with i. The [replay](track_chime_stencil.py) gets launches from the
one-pass observer. A separate invocation of the ordinary accelerated
runner receives only the raw row and sample coordinates. The
[tests](../../../tests/python/track_chime/test_track_chime_stencil.py) compare scalar and
accelerated results and an absolute-coordinate reference.

* [Phase](../../../Rule30/TrackChimeFrostFlightStencilPhase.lean) and
  [Ray](../../../Rule30/TrackChimeFrostFlightStencilRay.lean) prove that the
  bounded search succeeds and the contact offsets exist.
* [Contact](../../../Rule30/TrackChimeFrostFlightStencilContact.lean) and
  [Decode](../../../Rule30/TrackChimeFrostFlightStencilDecode.lean) give the
  physical row identities and exact decoding table.
* [Geometry](../../../Rule30/TrackChimeFrostFlightStencilGeometry.lean) proves
  causal separation. [Result](../../../Rule30/TrackChimeFrostFlightStencilResult.lean)
  proves the selected command theorem, uniqueness and equivalence to
  halting for the [fixed five-rule interpreter](../../penta/overview/README.md).
