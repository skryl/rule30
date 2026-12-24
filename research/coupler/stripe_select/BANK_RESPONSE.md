# First emissions respond at every higher rank

Take a [compiled word](BANK_DISPATCH.md) with n lower commands
and a program that gives opposite answers on the two settings of
its one input pin. Leave all higher ranks uninitialized. **At every
rank m greater than n** there is a common, arbitrarily late time T
at which the two runs perform opposite updates. One keeps the
current tap bit at the first subsequent emission. The other
complements it.

Each update recurs for both possible current bits. At the first
positive return of the entire lower field with the emitted bit in
the receiving tap, the same operation applies again to that bit.
The return takes P = 4 × 2^m ticks for a toggle and 2P for a hold.

The two starting rows differ in one cell. The chosen receiving
time and polarity can depend on the two candidate rows and the
rank but are common to both settings of the pin. The theorem
allows different receiving addresses and emission delays. It
does not put a clock or a comparator in the automaton.

## What one local observation carries

On the ray j moving west one site each tick, let Q(t) be the tap
bit. The first emission of index v strictly after t is recognized
by a 01 pair at j+3 and j+4 at time v+1. The pair becomes two
copies of Q(v) beside a high bit at v+2. The next tick uses this
command. See the [physical emission rule](BANK_RELAY.md).

Define D(t) = Q(t) XOR Q(v). This records only whether the tap
changed by the time of that first emission. Let M(t) indicate
an emission of index t+1, and p(t) be the incoming pulse at j−2.
From the Rule 30 update,

```text
Q(t+1) = Q(t) XOR p(t)
M(t+1) = NOT M(t) AND NOT p(t).
```

If M(t) is true, D(t) is p(t). Otherwise the first emission after
t is still the first emission after t+1. These two cases give

```text
p(t)   = D(t) XOR (NOT M(t) AND D(t+1))
M(t+1) = NOT M(t) AND [D(t) = D(t+1)].
```

After settling, D has period P. Q complements after P ticks and
the emission times shift by P, so both bits in the XOR flip.
D must change somewhere in each period. If it stayed constant,
the two equations would give Q(t+2) = Q(t) XOR D(t) throughout
that stretch. Q would return every four ticks, impossible since
P is divisible by four and Q complements.

At a change of D, the next M is zero. The equations now recover
every later pulse from D alone. The guard j−1 is always low.
Rule 30 can be solved for the left input, so two neighboring ray
histories recover the histories all the way west. The existing
[alignment proof](../stripe_quartet/SIGNAL.md) identifies the
receiver address and the original loaded bits from these histories.
Consequently **one full period of D distinguishes every earlier
loaded bit**, including the result at n. No emission delays or
pulse readings are needed in this comparison of the two streams.

## The repeated operation

For any two different loaded words, in every common settled
block of P ticks there is a date with opposite D. In the program
case, pick such a T late enough that the original emission of the
computed result q precedes T by more than j+3 ticks. A fixed
polarity e gives D(T) = q XOR e on both runs.

At T + kP the same q has been emitted at the sender with the
same lead time. The receiving tap alternates, and the next
emission follows after the same delay d between one and P ticks.
Thus at either current receiving bit r the outgoing bit is

```text
r XOR q XOR e.
```

All rays below j return after P ticks. An earlier return would
force the two controller rays at the preceding rank to repeat
forever with a period smaller than their proved least period P.
Indeed **every** return of the lower field has delay divisible
by P. Q itself alternates at these returns. The first positive
return with the output value therefore occurs at P for a toggle,
or 2P for a hold. Induction gives the update again at that date,
now with the previous output as r.

These are statements about sampling an unedited counter orbit.
The full lower comparison is an observation. A hold also has an
intermediate trial on the opposite bit at P. The emission index
can reach the return date, with the copies formed two ticks later.
The initial pin change forces a different first-emission operation.
This does not isolate the influence of one particular copy on its
own, select a fresh instruction each iteration, or send information
back to lower ranks. Turing universality remains open.

## Verification

The Lean namespace is `Rule30.WriteChain.Select.Bank.Response`.
See `identify`, `choose`, `earliest`, `chain`, `directPin` and
`generated`. The direct construction uses one literal sending bit
and four fixed cells after it. The common eastern suffix after
those cells is arbitrary. The compiled construction uses the
period-28 west and blank east of the word compiler.

```sh
lake build Rule30.CouplerStripeSelectBankResponseResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_response
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_response --compiled
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_response --compiled --deep
```

The forward replay checks the first marker, both copies and their
use. It reconstructs the incoming pulse and next mode independently
and searches every possible earlier return by comparing the lower
field. One full western period before the patch suffices to test
the untouched periodic exterior. Both initial bits are checked
for three successive returns on each run. The last command is a
longer optional replay.

| Sender | Receiving ray | Common tick | Waits for pins 0, 1 | Returns for pins 0, 1 |
|---|---:|---:|---:|---:|
| Literal at 0 | 118 | 1,026 | 1, 5 | 8, 16 |
| Compiled at 880 | 118 | 8,194 | 1, 5 | 8, 16 |
| Compiled at 880 | 214,124 | 500,000 | 2, 3 | 32, 16 |

These finite examples check observed returns at specific dates.
The proof uses its own conservative settling bounds and applies
to arbitrarily high ranks.
