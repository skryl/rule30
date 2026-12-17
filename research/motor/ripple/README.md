# The moving counter bit survives a chain of physical rewrites

The [Echo counter](../echo/README.md) returns a bit from arbitrarily far
inside initially blank space. Its 820-tick rounds hide 82 operations
each. Every ten ticks the bit has moved one cell to the right. During
those ticks a single site is written three times and cleared three
times. The next operation reads the result of the previous one.

There are two versions of the theorem.

* With a period-101 background on the left and zeros on the right,
  the same [copy and reset sequence](../../../Rule30/MotorRippleOrbit.lean)
  continues forever. The two rows differ initially just at site 200.
* On the original Echo boards, the sequence continues until a chosen
  comparison, then a period-137 receiver sends the result to site
  zero. Input 0 produces the alarm and input 1 is silent forever.
  [Every tick through the comparison read](../../../Rule30/MotorRipple.lean)
  has a site whose value matters to this answer.

These are repeated operations on one bit. They yield arbitrarily many
writes into fresh space. Independent record selection and a return at
a time determined by the computation remain open.

## What the cells do

Let I be the input site, d = I + k, and start at tick 10k with input
bit b. Each column below is one fixed physical cell during this visit.
A dot has no condition. The last line starts the following visit.

| Tick offset | d − 2 | d − 1 | d | d + 1 |
|---:|:---:|:---:|:---:|:---:|
| 0 | 0 | 0 | b | 1 |
| 1 | · | b | 1 | ¬b |
| 2 | · | 0 | ¬b | b |
| 3 | · | b | 1 | · |
| 4 | · | 0 | ¬b | 0 |
| 5 | · | b | ¬b | · |
| 6 | · | 0 | 1 | b |
| 7 | · | · | 1 | · |
| 8 | · | · | 1 | b |
| 10 | · | 0 | 0 | b |

The first write at d − 1 is the actual Rule 30 calculation
0 XOR (0 OR b). In the diagnostic below, changing just this newly
written cell on input 1 changes the later visits and the alarm.
The intermediate complement at tick 2 and the next site's rewritten
bit at tick 6 also have that property.

[The local proof](../../../Rule30/MotorRippleFrame.lean) requires only a
33-cell reference pattern on input 1. For input 0 the two rows must
agree strictly below d, and d and d + 1 must hold 0 and 1. All higher
cells on input 0 are unrestricted. A Compass marker lemma propagates
the first disagreement to d + 1 after ten ticks. A light cone keeps
the lower parts equal, including any receiving circuit farther left.
[The intermediate values](../../../Rule30/MotorRippleStep.lean) use a kernel
check over the 256 assignments of the next eight cells on input 0.

## A separate diagnostic for each tick

Start with the silent input 1. At tick 10k + t, flip exactly the
single site d + offset from this table, then let Rule 30 run.

| t | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Offset | 0 | −1 | 0 | 2 | −1 | 2 | 1 | 1 | 3 | 2 |

The [flip proof](../../../Rule30/MotorRippleEdit.lean) obtains the input-0
marker condition at the next step. [Induction](../../../Rule30/MotorRippleChain.lean)
then gives the entire input-0 table on every subsequent visit while
preserving the common prefix. Even the altered tail beyond the marker
is allowed by the [receiver proof](../../../Rule30/MotorRipple.lean).
The ordinary runs contain no flips. The offset list identifies one
sensitive site per tick, including control cells whose ordinary
value may be the same on both inputs.

For the Echo launch indexed by q the last read is at tick
10N, with N = 82(9q + 2). The comparison uses the value at I + N.
The theorem includes the endpoint flip there. The alarm always looks
for 1, 0, 0 at site zero at ticks u, u + 1, u + 11, for any u.
No upper time bound enters the detector.

## Verification

```sh
lake build Rule30.MotorRipple
make orbit_fast
python3 -m unittest discover -s tests -p test_motor_ripple.py
python3 -m research motor_ripple 0 --full
python3 -m research motor_ripple 1 --edit 5416 --full
```

[The replay](motor_ripple.py) samples the cells in the table, the
return write and direction, and the trace at site zero. [Tests](../../../tests/python/motor/test_motor_ripple.py)
include each diagnostic phase on both layouts. The full replay has
a finite horizon. The Lean results cover infinite operation on the
first layout and infinite silence of the rejecting second layout.

The AVX-512 run at q = 0 reported the first alarm completion on
input 0 at tick 342,512. At q = 1 the diagnostic above flipped site
503,026 at tick 5,416. This was the phase-6 rewrite, already 312
cells beyond the start of the initially blank tail. The changed run
passed every later visit through the last read at tick 9,020 and
gave the first alarm completion at tick 1,734,703.
