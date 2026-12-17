# A fixed background for a moving tape and a finite bank of retries

One Rule 30 row carries the **entire moving Queue clock**, a
generated head letter, a westbound transmission and a fixed
receiver. All installations share the same absolute period-101
western background and a blank east. The live tape can keep
executing after the receiver has shut down.

The [indefinite retry construction](../bridge/README.md) has
a different tradeoff. Its receiver keeps repeating, with a
size-dependent western period and a finite band of certified
physical ranks. Here a finite bank can make as many attempts as
requested. The final return shuts down the receiver and leaves
the common western field available to certify every rank.

## What the detector sees

Choose n ≥ 0 and r ≥ 0. The input is `Fuse.input n v true` for
the cyclic tag program [Flag](../../../Rule30/CopperFuseCode.lean).
Install the [encoding](../../../Rule30/MovingReelFiniteEncoding.lean)
with k = 2r+1 using v followed by n zeros. Both choices of v
have the same patch geometry, scheduled contact and retry count.

At command K = 92+14n the tape begins with four generated
letters v110. They follow the original input. The first letter
occupies rank K+1, physically site 23+6m at tick
T = 128 × Fuse.epoch n true. A Rule 110 gate reads that cell
and its two neighbors. The result travels west to the retry
circuit, reaching sites 8…10 at U = T+24+10m.

For v = 0 the tape reaches 0110 and eventually empties.
Each j from 0 through r gives two deliveries.

| Tick | Observation |
|---|---|
| U + 13 + 26,734j | Sites 3…6 carry 1100. Site 2 is busy. |
| U + 1,602 + 26,734j | No report. |
| U + 13,380 + 26,734j | The same payload reaches a ready receiver. |
| U + 14,969 + 26,734j | Report. |

For v = 1 the tape stays productive. There are no reports.
The [all-time theorem](../../../Rule30/MovingReelFiniteResult.lean)
checks **every** ordinary start from tick zero. Either
[short detector](../short/README.md) succeeds exactly on
the report line of the table for v = 0, including the last
report and excluding every later start.

* Read `01110101011111` at sites −958…−945 on a single row.
* Or read `10100000101` over eleven ticks at site −948.

[One diagnostic inversion](../../../Rule30/MovingReelFiniteSwitch.lean)
of the generated head at T exchanges the two entire futures.
The unmodified runs use Rule 30 alone.

## Why the clock remains physical

[Release](../../../Rule30/MovingReelFiniteRelease.lean) feeds the final
receipt into an unbroken period-101 field. [Pins](../../../Rule30/MovingReelFinitePins.lean),
[Path](../../../Rule30/MovingReelFinitePath.lean) and [Install](../../../Rule30/MovingReelFiniteInstall.lean)
show how the finite return bank matches the repeated controller
through the required attempts. [Cone](../../../Rule30/MovingReelFiniteCone.lean)
and [Signal](../../../Rule30/MovingReelFiniteSignal.lean) transfer all tests
up to and across the last launch. The eventual reference trace
excludes every later alarm.

The [western proof](../../../Rule30/MovingReelFiniteWest.lean) uses a
cycle of five 010 marks. Moving backwards five ticks costs
51 cells of the certified half-line. If L = U+1,120+13,367k is
the release time, the initial field extends through

```
−928 − 51 floor(L/5) − [0,22,29,34,38][L mod 5].
```

The [header](../../../Rule30/MovingReelFiniteHeader.lean) chooses m
between 4(T+24)+100 and 4(T+24)+300, even, so that L mod 101
is 27. This cancels the phase shift for all n and k. The
western background at i is bit i mod 101 of the integer
863665196630573900275863889223, indexing from the low bit.

Every dyadic comparison of duration 128 × 2^j has a mismatch
in this field. [Clock](../../../Rule30/MovingReelFiniteClock.lean) uses
these witnesses to certify all physical taps.
[Tape](../../../Rule30/MovingReelFiniteTape.lean) proves a unique
positive duration and the next full moving tape state at
every live command. The same clock reads the actual head
that initiates delivery.

At n = 0, r = 1 the transport length m has 121 binary digits,
down from 1,837 in the previous installation. The first contact
still takes about 5 × 10^35 ticks. The clock and its full tape
parser remain nonlocal. A fixed local receiver reports one
prearranged generated head. Its retries reuse the stored answer.
An autonomous handoff from an unscheduled later head on a
general cyclic tag tape remains open.

## Reproduction

```sh
lake build Rule30.MovingReelFiniteSwitch
make orbit_fast preload_fast
python3 -m research moving_reel_finite
python3 -m unittest discover -s tests -p 'test_moving_reel_finite.py'
```

The [native checks](moving_reel_finite.py) use smaller dyadic
ranks and T = 128. They reconstruct the full patch and verify
three extra periods against the inverse. They check the rank
change, generated result, every transport hop and delivery, and
both short tests through 2,500 ticks after the final release.
At rank 1 and k = 1 the 245,488-cell patch reports at 23,941.
At rank 2 and k = 3 the 506,532-cell patch reports at 22,861
and 49,595. Both companion runs stay quiet in the checked interval.
The infinite-time and full source claims use Lean.
