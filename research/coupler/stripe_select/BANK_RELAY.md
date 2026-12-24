# Two transfers with data-dependent return times

[Recurrent pairs](BANK.md) can feed another register with a
**variable operand**. A new 01 at the receiver issues the second
transfer. The time of that event depends on the first value sent.

For three simultaneous bits a,b,c on rays 30, 118 and 214124,
the intermediate pair writes **a AND b** and **NOT a**. It then
sends **NOT (a XOR b)**. The last pair emits **c XOR (a OR b)**.
The computation uses ordinary autonomous Rule 30 on a finite patch
with the period-28 western background and blank east.

This supplies a recurrent nonlinear operation on live operands.
The later input triples follow a particular counter cycle. [First returns at all ranks](BANK_CASCADE.md) continue the
protocol through unboundedly many registers with variable masks.
Choosing an arbitrary new instruction at each return remains open.

## A physical trigger and two first returns

Ray j at tick t denotes physical site j−t. At each tap j, C and D
are rays j+3 and j+4. Use the following event convention. An emission
at index u means that C,D are 01 at tick u+1. One tick later they
both equal the tap bit at u. Exactly one of the two changed, and D
and its eastern neighbor now form a two-cell command. The receiver
needs no intervention to send it.

Let t be a high pulse on ray 28 after setup. The three simultaneous
inputs are on the taps at t+1. All sufficiently late high pulses work,
with no condition on a,b,c. A single orbit visits all eight triples
in every eight consecutive launches.

| Index | Physical event |
|---|---|
| t+1 | Ray 30 emits a. |
| A = t+44 | Ray 116 receives a. The old bit at 118 equals NOT b. |
| A+1 | Ray 118 holds h = NOT (a XOR b). |
| A+3 | Rays 121 and 122 hold a AND b, NOT a. |
| V | The first emission at 118 after A sends h. |
| B = V+107002 | Ray 214122 receives h. The old bit at 214124 equals (NOT c) XOR (a AND b). |
| B+1 | Ray 214124 holds the answer c XOR (a OR b). |
| W | The first emission at 214124 after B sends that same answer. |

The table uses the event index for each emission. The actual W
command is on rays 214128 and 214129 at W+2. The following delays
are theorems for all returns.

| a | b | V−A | h | W−B | W−t | Answer |
|---|---|---:|---:|---:|---:|---|
| 0 | 0 | 2 | 1 | 3 | 107051 | c |
| 0 | 1 | 2 | 0 | 2 | 107050 | NOT c |
| 1 | 0 | 4 | 0 | 2 | 107052 | NOT c |
| 1 | 1 | 4 | 1 | 5 | 107055 | NOT c |

In particular a controls the first waiting interval. The ordered
pair of waiting intervals distinguishes the four lower inputs.
These times describe the evolution. No clocked commands are fed
back into the automaton.

There is one merge in each four-launch cycle. A launch on 11 is
followed four ticks later by 00 with the upper bit complemented.
They use distinct intermediate emissions and share the final W.
Both require the same answer. The other successive launches have
strictly increasing final indices. This limits interpretations
of the output as a stream of separate records.

## What travels

At both departures, start at the newly written D. Along a
right-moving physical signal, the ray index increases by two per
tick. The flight from ray 34 to ray 116 takes 41 ticks. The flight
from ray 122 to ray 214122 takes 107000 ticks. Rule 30 adds an XOR
mask determined by the strictly eastern suffix of the departure
row. Both accumulated masks to the incoming pulse cells are zero.
At the receiver D, three ticks farther along, the mask is one.
This is a net mask over the entire path. Individual steps may
invert the bit.

The Lean proof also gives a causal test. Fix the suffix strictly
east of the sending D at departure. For every row with this suffix,
arbitrary changes at or west of D leave the old receiving pair
unchanged. The new receiving D always equals the complement of
the sending D. This test concerns a family of hypothetical rows.
All actual commands and equivalences in the timing table hold
on the untouched orbit. In particular, the identity relating the
upper old bit to the earlier AND value does not by itself prove
that an isolated change at C would change that old bit.

## Compiling a program output as c

The compiler accepts an arbitrary finite [gate program](GATES.md)
and two chosen bits a,b. It preloads two lower registers and adds
one fixed-duration put to correct the phase of the upper result.
The polarity of that put depends on the lower inputs and the
program duration. It can be fixed before the initial command z
is supplied. Changing z changes a single physical site.

Let S be the first phase-zero tick at or after handoff. At S the
three taps contain a, b and the actual program result on z.
At t = S+31+32k for every natural k, the same triple enters
the two transfers. The other seven launches in each period
also occur. The three markers synchronize within 16 ticks because
each address flips at least once over its half-period. A kernel
checked 32-step table, proved from the local rule and the existing
three-tap transition theorem, gives the timing identities.

## What survives at arbitrary ranks

For any two active ranks i and j in order, compare four time
translations on one orbit. Their lower histories below i agree,
the sending bit takes either value, and the old receiving bit R
takes either value independently. All four contacts have the same
receiver mode M, the same fixed XOR correction from the sender to
the arriving pulse p, and the following actual writes. M means
that the receiver's C,D just before the write are 01.

| M | New C | New D |
|---|---|---|
| 0 | p AND NOT R | NOT p |
| 1 | p XOR R | p XOR R |

For R = 0 the pre-write records are identical in the two cases
with opposite sending bits. They are 00 in mode zero and 01 in
mode one. Opposite pulses toggle opposite destinations.

To find a common mode, compare receiver histories shifted by the
sending half-period P. Neither marker stream has consecutive highs.
If they disagreed for P+1 consecutive indices, they would alternate,
impossible for an even shift P. Once they agree they stay equal up
to the first differing pulse. Such a pulse must occur because equal
pulse and guard histories reconstruct the sending bit to the west,
where the shift complements it. Shifting by the receiving
half-period then supplies both old target bits without changing
the mode. All four contacts recur indefinitely.

The sending tap can retain a copy of an earlier 01 write through a
common XOR correction. For same-parity ranks there is also an exact
flight from the tap at the later departure. An infinite same-parity
subsequence exists with unbounded distances. The general proof
allows a wait between the sender's marker and departure, and neither
mode can be freely prescribed by this argument. The stronger result
with direct flights from fresh D cells and immediate use of the
first return is established for the two specific transfers above.

## Checks

The [independent replay](coupler_stripe_select_bank_relay.py)
samples raw windows of the unmodified orbit, finds the first 01
events and checks the commands. The default samples sixteen
launches on one seed. Option `--all` checks eight separately
compiled inputs.

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_relay
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_relay --all
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_relay
lake build Rule30.CouplerStripeSelectBankRelayResult
```

Lean namespace `Rule30.WriteChain.Select.Bank.Relay`

* [Local operation](../../../Rule30/CouplerStripeSelectBankRelayMode.lean),
  [common mode](../../../Rule30/CouplerStripeSelectBankRelayMatch.lean),
  [four operand cases](../../../Rule30/CouplerStripeSelectBankRelayProgram.lean),
  [unbounded family](../../../Rule30/CouplerStripeSelectBankRelayFamilies.lean)
* [Causal path](../../../Rule30/CouplerStripeSelectBankRelayFlight.lean),
  [flight from D](../../../Rule30/CouplerStripeSelectBankRelayContact.lean)
* [Synchronization](../../../Rule30/CouplerStripeSelectBankRelaySync.lean),
  [timing](../../../Rule30/CouplerStripeSelectBankRelayTimes.lean),
  [first returns](../../../Rule30/CouplerStripeSelectBankRelayRoute.lean),
  [all launches](../../../Rule30/CouplerStripeSelectBankRelayStream.lean)
  and [merges](../../../Rule30/CouplerStripeSelectBankRelayMerge.lean)
* [Compiler](../../../Rule30/CouplerStripeSelectBankRelayCompile.lean)
  and [final command](../../../Rule30/CouplerStripeSelectBankRelayResult.lean)
