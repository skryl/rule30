# Loading a word of first returns

For any n at least two, choose n bits and a finite
[gate program](GATES.md). A finite Rule 30 patch on the same
period-28 western and blank eastern backgrounds emits the chosen
bits in order at the first n taps of a [cascade](BANK_CASCADE.md).
The next tap emits the actual program result. It can be arbitrarily
far from the first tap.

There is **one literal input bit** for the gate program. The patch
outside that cell is prepared before its value is known. On every
trigger from the designated one onward the two input settings have
the same emission times through rank n and the same lower commands.
Their top commands have exactly the XOR difference of the two
program results, indefinitely.

One fixed Boolean function per rank advances this staggered word
between triggers. The functions are independent of the program,
load date, width and eastern continuation of the installed bank.
Every lower bit is essential to the next top emission. Choosing
a different initial lower word may change many physical cells.

## Predicting the first emission without knowing its value

Ray j at time u is physical site j−u. At the load time S, the
receiver at each initialized tap j has a permanent low at j−1
and a high at j+1. The input pulse on j−2 depends only on the
lower simultaneous bits and the carrier phase. Denote this pulse
at tick S+d by p(d). The tap bit changes by XOR with p(d).

An emission of index S+d+1 uses a 01 marker on rays j+3 and j+4
at tick S+d+2. The marker condition M obeys

```text
M(d+1) = NOT M(d) AND NOT p(d).
```

A high pulse resets this recurrence. Every rank i has such a
pulse within its half-period Pᵢ = 4 × 2^i. A model started with
M(0) = 0 agrees forever after Pᵢ ticks, irrespective of the actual
initial marker. Hence from that point the date of each next
emission can be calculated from strictly lower bits alone.

Take the first trigger tick congruent to three modulo four at
or after S + max(31, Pₙ). A high on ray 28 occurs there. Predict
the first emission at the first tap after this trigger. Add the
physical flight to the next tap and predict the first emission
after arrival. Repeat this rule. These are calculations for the
encoder and the proof. The orbit runs without outside input.

If Dᵢ is the predicted delay from S to the emission at i, its
bit equals the simultaneous bit at S XOR the parity of all pulses
before Dᵢ. Assign the simultaneous bits from low rank to high
rank, compensating for this parity at each step. The last parity
is known before the final input is supplied. One extra fixed-time
instruction applies the last correction to the gate output.

After 2^(n+1) more triggers the same word reappears, with all
emission dates translated by exactly 2Pₙ ticks. This holds from the
designated trigger. The interval until the first trigger excludes
the time for the initial load and the flight to each tap.

## A fixed transition on emitted bits

Write eᵢ for the command on the current trigger path and eᵢ′ for
the one on the following path. For each rank i there is a fixed
table Fᵢ on the i lower commands with

```text
eᵢ′ = eᵢ XOR Fᵢ(e₀, …, eᵢ₋₁).
```

The argument uses a second description of the same event. Start
at the simultaneous tap word **one half-period Pᵢ before the
trigger**. The lower bits there equal the simultaneous bits at
the trigger, and the tap at i is complemented. Its first-return
date is still predicted from just the lower bits. The command
is therefore the present simultaneous bit XOR a fixed function
of the lower simultaneous bits. This triangular change of
coordinates is invertible, one bit at a time.

Decode, advance the simultaneous bits four ordinary ticks, and
apply the same change of coordinates. This defines Fᵢ without
referring to any particular program. XOR over all entries of Fᵢ
gives one. Indeed every lower command word occurs once in one
half-period, and the changes telescope to a complement. A table
independent of any one variable would have XOR zero.

Consequently every lower command can change the next top
command with the other current commands fixed. The same two
preparations show this for both settings of the input pin. If
the program distinguishes its two inputs, all four combinations
of the current and following top command occur across these
preparations and pin settings.

## Scope

This is an invariant for a specific reversible counter process
on every finite initialized prefix. The emitted word is assembled
from events at different physical ticks. The compiler does not
choose the tables Fᵢ. The growing taps beyond the preload can still
be followed by the cascade theorem, but this proof assigns the
fixed tables only through the loaded rank. It supplies no return
to lower taps, arbitrary instructions during a run or unbounded
writable tape simulation.

## Verification

The Lean namespace is `Rule30.WriteChain.Select.Bank.Dispatch`.
See `onePin`, `play`, `pinDifference`, `current`, `execute`, `odd`,
`independent` and `four`.

```sh
lake build Rule30.CouplerStripeSelectBankDispatchResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_dispatch --all
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_dispatch
```

The replay prepares the first three ranks by scanning incoming
pulses. A separate forward simulation samples the physical markers,
copies and next use for 17 successive triggers on each of eight
rows. For this identity-valued program the first designated pulse
is at tick 879. These are emission indices on the physical path.

| Requested lower commands | Simultaneous preload | Final correction | Emission indices |
|---|---|---:|---|
| 00 | 10 | 0 | 880, 925, 107929 |
| 01 | 11 | 0 | 880, 925, 107930 |
| 10 | 00 | 1 | 880, 927, 107931 |
| 11 | 01 | 1 | 880, 927, 107934 |

Both input choices give each listed timing. The three observed
bits (a,b,c) advance to (NOT a, b XOR NOT a, c XOR (NOT a AND b)).
This is binary increment with the low bit inverted. The table of
dates and the concrete three-bit replay are finite checks. The
general Lean proof does not rely on them.
