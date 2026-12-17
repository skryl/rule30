# A generated tape crosses an arbitrary number of Canal stations

Run the cyclic tag program **(0, 1, 01)** on **pq1**. The program and
four inputs are the [Cycle example](../../watch_head_canal/meter_thirteen_cycle/README.md).
Here the sender and receiver can be arbitrarily far apart. The only
input-dependent sites are two individual cells on the ordinary
periodic medium. Rule 30 generates the leading symbol of the eighth
and ninth tapes. Changing just one of those generated cells reverses
the eventual outcome.

Choose any natural number n, including zero. Take the ordinary
two-sided [Canal](../../watch_head_canal/overview/README.md) at phase 11. At **d = 533n**
set **d+52 to 1−p** and **d+54 to q**. Both sites are normally low.
There are no other changes in an ordinary run. In particular the
initial condition for 101 is the bare clock.

| Tape | Raw cells at +52,+54 | Tape 8 | Tape 9 | Tape 10 | Tape 11 | First 1001 at site −3 |
|---|---|---|---|---|---|---|
| 001 | 10 | 1 | 01 | 1 | 1 | Never |
| 101 | 00 | 1 | 01 | 1 | 1 | Never |
| 011 | 11 | 1 | 01 | 1 | 1 | Never |
| 111 | 01 | 01 | 1 | 0 | ε | 229 + 1677n |

Command indices start at zero. The three continuing runs return to
the repeating sequence 1, 01, 1. The same four-bit sliding window at
one fixed site detects emptiness for all inputs and distances. The
window has no clock, distance or phase input.

## What is transmitted

For commands 0 through 7 the tape is visible on each successive tick
using sites d+50 through d+59. The display uses individual cells or
their complements for payload and optional occupancy, as specified
in [GateCycle](../../../Rule30/CanalBallotGateCycle.lean). For example, when
the second deletion has finished, site +51 read inverted gives the
remaining 1. A low at +53 includes the generated 0 and a low at +55
includes the generated 1.

* At tick **63** the actual cell at **d+50** is high precisely for
  input 111. If high, display d+49, followed in either case by d+47.
  This gives 01 or 1.
* At tick **86** the actual cell at **d+44** carries the same bit.
  If low, display d+43, followed in either case by d+40. This gives
  the ninth tape, 01 or 1. At each of these two readings every site
  west of the decision cell agrees with the undisturbed field.
* At **221 + 129k** read around **j = d−41k**. If j+1 is low,
  display j, followed in either case by j−1. This is an exact copy
  of the ninth tape for **every k ≥ 0**. On the positive branch it is
  the first 01 at j,j+1, with the following sixteen sites starting at
  j+1 equal to `0x0adb` in low-site-first order. The other branches
  never give 01 there. At k = 13n the reader is at the origin.
* Seven ticks after that receipt, at **228 + 1677n**, the single
  bit at −2 is tape 10. One tick later tape 11 is empty when −3 is
  high and otherwise consists of the bit at −7. On continuing runs
  repeat the final three local views at the origin every thirteen
  ticks, using gaps of seven, one and five ticks.

The [Thirteen queue](../../watch_head_canal/meter_thirteen/README.md) independently
reads the same dynamics at the origin. The positive request reaches
it on lap 17 + 129n. Its first 00100 at −11 ends twelve ticks after
the cyclic tag display has first emptied.

## Two independent interventions

Write a = 1−p and b = q. Let u and v indicate optional diagnostic
flips at tick 63, site d+50 and tick 86, site d+44 respectively.
The first cell before any flip holds p AND q. The second before its
flip holds (p AND q) XOR u. Every relay, the stationary alarm and the
Thirteen drain follow **(p AND q) XOR u XOR v**, with unchanged
positive dates. This checks all sixteen combinations.

In tape terms each flip inserts or removes a single leading zero.
The entire command suffix follows the substituted tape. An edit is
an external comparison on a copy of the trajectory. Neither edit
is needed to generate the ordinary report.

For any nonzero combination of a, b, u, v, the signal calculation
allows *arbitrary initial sites beyond d+423*. The negative branches
in that class lock by tick 412. The all-zero case uses the full
periodic continuation. These are specific guard assumptions. The
two decision cells alone have no claimed immunity to an arbitrary
replacement of everything east of them.

## Scope

The queue length in this family is bounded by four. Travel time and
the number of relays are unbounded. The number of distinct source
commands preceding a positive result is fixed. The construction
uses the natural medium and a different entrance from the
[exact Poll aperture](../ballot/README.md). Generating an arrival after
an arbitrary computation remains open.

## Reproduce

```sh
python3 -m research canal_ballot_gate 11 --distance 1
python3 -m research canal_ballot_gate 11 --distance 1 --switches 10
python3 -m research canal_ballot_gate 11 --distance 1 --switches 11
python3 -m unittest discover -s tests -p test_canal_ballot_gate.py -v
lake build Rule30.CanalBallotGateTag
```

The first and third examples empty at tick 1906. The second keeps
cycling. The [replay](canal_ballot_gate.py) computes the displayed
words from actual Rule 30 light cones and checks them against a
separate cyclic tag execution. It checks finite prefixes. The Lean
proof covers the infinite future.

* [Gate](../../../Rule30/CanalBallotGate.lean) and [GateMatch](../../../Rule30/CanalBallotGateMatch.lean)
  certify the finite computations and their eastern margins.
* [GateRead](../../../Rule30/CanalBallotGateRead.lean) and [GateRoute](../../../Rule30/CanalBallotGateRoute.lean)
  prove the generated bits, precise packet and persistent silence.
* [GateClock](../../../Rule30/CanalBallotGateClock.lean) proves the two
  stationary Thirteen alarms and their first dates.
* [GateRelay](../../../Rule30/CanalBallotGateRelay.lean) proves every copy of
  the ninth word. [GateTag](../../../Rule30/CanalBallotGateTag.lean) proves
  the complete tape display, causal substitutions and first empty
  alarm on all four ordinary inputs.
