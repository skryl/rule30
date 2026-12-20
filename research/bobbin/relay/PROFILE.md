# One hidden bit through arbitrarily many ordinary updates

At tick zero two initial rows differ only at site −1. Both have a blank
right exterior, site −2 low, and one common ultimately periodic left
exterior. At tick one site −2 contains the generated bit y. There are
two ways to use the storage.

* Leave a repeating P instruction stream in place. Every visible
  [five-state register](RAIL.md) alternates 3, 1, 3, 1, … identically
  for both inputs. On this same infinite orbit a second schedule reads
  the complement of y at one raw site infinitely often.
* Choose a release after 4n+5 ordinary instructions. The controller
  then takes state 4 for y=0 or state 1 for y=1. A fresh instruction z
  exposes y XOR z at a raw site. An arbitrary further instruction
  stream can run. All finite programs over an eventual P stream use
  one common periodic exterior, with a fixed 144-site phase shift
  relative to the infinite storage construction.

In either case, set only site −2 at tick one to v in a diagnostic copy.
Every later answer uses v even when y differs. There are no later edits.
The untouched orbit is the case v=y.

This gives **one extra bit** hidden from the visible register. Unlimited
storage time does not establish unlimited capacity. The output dates and
positions are externally scheduled. The release count is selected at
initialization. There is no claim of a physical halt detector.

## Reproduce the results

```sh
lake build Rule30.BobbinRelayRailProfileDispatch
python -m research.bobbin.relay.bobbin_relay_rail_profile -n 2 --continuation 10110
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_profile.py
```

The script checks all possible unknown incoming triples in the
transition tables, then replays the initialized prefixes using one
forward tick and the exact inverse-scan identities for the later
dates. It avoids enumerating the exponentially many intervening ticks.

| y | tick-one value v | visible registers | released registers | raw XOR |
| --- | --- | --- | --- | --- |
| 0 | 0 | 3131313131313 | 31013 | 1 |
| 0 | 1 | 3131313131313 | 02431 | 0 |
| 1 | 0 | 3131313131313 | 31013 | 1 |
| 1 | 1 | 3131313131313 | 02431 | 0 |

## The schedule

Ray i means physical site t−i at tick t. The first 21 rays at tick zero
are 0xaa5b for y=0 and 0xaa59 for y=1 in low-bit-first order. The rest
is one inverse scan of the chosen instruction stock. The header ends
in zeros, so the stock appears untouched after the first forward tick.

After j positive visible instructions put D=21+36j and K=3j.

* At tick 1+2^D−K, rays D−36 through D−1 hold the visible register.
* For j=4n+5, tick 1+2^D−(K+13) reads the complement of v on ray D−1.
  At fixed D this sample precedes the visible read by thirteen ticks.
* In the finite-release run, at tick 1+2^(D+36)−(K+15), ray D+3
  contains v XOR z. The other 35 sites of the first released register
  also agree with the selected state and instruction.

## How the extra information travels

A cut has a **vertical profile** of sixteen trits. The trits describe
the incoming scan carry at that ray through sixteen successive inverse
scans. The visible controller uses only the first three. An ordinary
instruction advances the cut by 36 rays and consumes three scans.
Drop the first three trits and append any three more. Sweep the
new register across this profile. Each result below is independent
of all 27 choices for those unknown trits.

| profile | trits | visible state | next profile under P |
| --- | --- | --- | --- |
| E0 | 0202121002021212 | 1 | O0 |
| O0 | 2120202212022212 | 3 | E1 |
| E1 | 0202121002021210 | 1 | O1 |
| O1 | 2120202212020202 | 3 | E0 |

Two instructions after the tick-one write reach E(1−v), four reach
E(v), and 4n+5 reach O(v). Both O profiles begin with 212020221202.
The twelve common scans can be prepared in the next stock by reversing
the scan transducer on this known prefix. Consuming those scans reveals
221 or 020, the ordinary labels 4 and 1.

## Proof map

[Profile](../../../Rule30/BobbinRelayRailProfile.lean) defines vertical
profiles and the cut identities. [Table](../../../Rule30/BobbinRelayRailProfileTable.lean)
and [Advance](../../../Rule30/BobbinRelayRailProfileAdvance.lean) prove
the four-step cycle.
[Seed](../../../Rule30/BobbinRelayRailProfileSeed.lean) verifies the
single-site startup. [Physical](../../../Rule30/BobbinRelayRailProfilePhysical.lean)
proves the infinite reads and the effect of the unique diagnostic edit.
[Exterior](../../../Rule30/BobbinRelayRailProfileExterior.lean)
proves the periodic tails and finite patch bounds.
[Dispatch](../../../Rule30/BobbinRelayRailProfileDispatch.lean)
proves all invisible updates and the fresh program after release.
[Boot](../../../Rule30/BobbinRelayRailProfileBoot.lean),
[Hold](../../../Rule30/BobbinRelayRailProfileHold.lean) and
[Release](../../../Rule30/BobbinRelayRailProfileRelease.lean)
give an alternative initialization through the [OR instruction](REENTER.md).

[Unbounded unary storage](RAIL_COUNT.md) uses a different profile
with a variable number of pulses and a terminal marker. It supports
increment, clear, a positivity probe and guarded comparison.

## Choosing operations on a shared schedule

The [seven-trit transport law](RIGID.md) explains why long counts
in the original encoding have a forced rate of change. The
[15-trit counter](FIFTEEN.md) takes an independent pair of instruction
bits for every step. Increment, hold and guarded decrement now take
the same number of rays and scans.
