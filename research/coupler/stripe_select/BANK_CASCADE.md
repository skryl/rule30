# Physical first returns through unboundedly many taps

The [two verified transfers](BANK_RELAY.md) extend to an unbounded
sequence of physical emissions on the **same finite-patch orbit**.
Each emission sends a fresh copy of its tap bit toward the next
register. There, take the first emission after the copy's arrival.
Use this rule at every rank and for every high pulse of the same
trigger ray. Rule 30 runs continuously throughout.

There are two ways to observe the receiver. Read its bit at each
arrival, or read the command it emits on the following first return.
In each case, every adjacent pair of ranks admits arbitrarily late
groups of four trials with the following property. For a fixed
polarity z shared by the group,

```text
    q = command emitted by the sender for this trigger
    r = receiver bit for this trigger
    receiver bit for next trigger = q XOR r XOR z
```

All four combinations of q and r occur, with the same histories
strictly west of the sender and identical gaps between successive
sender emissions. The bits are samples of actual cells on the
untouched orbit. The external work is to identify the rank
addresses, follow paths in spacetime, and compare occurrences.
Rule 30 receives no instructions from this procedure.

## How a path continues

Ray j at tick u is cell j−u. After setup, pulses on ray 28 occur
every four ticks. The first emission at ray 30 after such a pulse
has index u one tick later. An emission of q at tap i means that
the tap holds q at u, rays i+3 and i+4 hold 01 at u+1, both hold q
at u+2 with a high neighbor at i+5, and that neighbor holds NOT q
at u+3.

If j is the next tap, launch from i+4 for an even gap and i+3 for
an odd gap. In either case the chosen copy is on the exact
rightward path to j−2. Its arrival time A is

```text
    d = floor((j−i−5)/2)
    A = u+2+d
```

Ray j−2 then holds q XOR a mask determined by the suffix strictly
east of the chosen copy at launch. At A+1 the receiving tap
incorporates this incoming pulse by XOR. The copies' flight and
the receiver's next emission need no reserved idle period.

Take the **first** full emission at j with index greater than A,
then repeat. This selects a well-defined path at every depth. For
each rank there is a finite setup time after which its next event
is precisely its first 01 and the gap after arrival is at most
its half-period plus one tick. No common setup time for infinitely
many ranks is assumed. Along each path the event indices strictly
increase without bound. Distinct trigger paths can merge, even
permanently. They do so already at the third tap.

For the first two links this rule picks exactly the events of
[BANK_RELAY.md](BANK_RELAY.md), with zero flight masks. For any
finite [gate program](GATES.md), two chosen bits a,b and one input
bit z, there is a finite patch for which the first three commands
on every eighth trigger are a, NOT (a XOR b), and the program
result on z XOR (a OR b). The background has period 28 on the
west and is blank on the east.

## Why the sender matters

Write P for the sender's half-period, equal to four times two to
the power of its rank. Moving the trigger forward by P ticks
leaves all lower emitted bits fixed. After rank-specific setup
it translates the two sender emission dates and both receiver
arrival dates by P, with the sending tap complemented. The
receiver's own half-period is 2P. A shift by 2P keeps the sender
fixed, complements the receiver, and translates its return date.

For either receiver observation write f(t) for the bit obtained
from trigger t. Consider the net change f(t) XOR f(t+4). It
cannot agree with its translate by P throughout any P-tick
block of trigger pulses. Otherwise, XOR the successive changes
over two such blocks. All interior terms cancel and the two
blocks contribute the same parity, contradicting
f(t+2P) = NOT f(t).

Choose a trigger u witnessing disagreement. The triggers at
u, u+P, u+2P and u+3P give the four trials above. Each trial
compares its own trigger to the next one four ticks later. This
argument applies separately to the two receiver observations.
Their witnesses may be different.

For the **arrival** reading all four receiver intervals have the
same positive duration. Each net change is exactly the parity
of the physical pulses on j−2 in the half-open arrival interval.
At least one actual pulse must differ between the complementary
sender phases. For the **emission** reading the parity identity
runs between the two emission dates. Those durations may vary.
Each emitted command supplies the next path segment.

There is a separate causal check for the direct flight. Changing
the chosen copy in a hypothetical launch row while fixing the
strictly eastern suffix reverses the pulse at A and the new D at
A+3, preserving the old receiving tap and pair. This is a local
sensitivity theorem. The four ordinary trial stretches may also
differ in the suffix. Isolated-copy control of the entire later
return is open.

## One fixed law on all lower emitted bits

At rank n, the net change of either observation between two
successive triggers is a fixed Boolean function of the n lower
commands for the **second** trigger. The input word is staggered
across ranks. Its bits occur at individual first returns. In
every sufficiently late block of 2^(n+1) triggers all n-bit
inputs occur with either old receiver value.

The lower word uniquely identifies the trigger time modulo the
rank's half-period. The net change repeats after that shift,
because both endpoint bits complement. XOR the entries of the
table once each. The successive changes telescope to a single
complement, so the parity is one. In particular each lower bit
is essential when the others are fixed.

This is an unbounded triangular counter process. The tables are
determined by the orbit. The construction has no arbitrary
instruction stream or return path to lower rays. A reversible
counter cycle on every finite prefix leaves the general memory
and universality problems open.

## Verification

The Lean namespace is `Rule30.WriteChain.Select.Bank.Cascade`.
The main results are `limitless`, `input`, `arrivalGroups`,
`emissionGroups`, `unbounded` and `cascade`. The physical pulse
identities are `contactSum` and `commandSum`.

```sh
lake build Rule30.CouplerStripeSelectBankCascadeResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_cascade
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_cascade --example four
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_cascade
```

The default replay evolves a compiled row directly, with the first
three emission indices 880, 925 and 107930. It checks 17 trigger
paths, the pulse parities and both groups of translated trials.
The optional four-rank example is a separate finite test with
two ones on blanks. It uses taps 8, 29, 400 and 87867, with a
two-tick trigger stride. Its last flight takes both possible mask
values and the two receiver observations have different witnesses.
That example illustrates the timing issues outside the compiled
family. The `small` example checks three of those taps using the
Python runner alone.
