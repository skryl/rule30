# A local register that reuses each emitted value

Four cells in a single Rule 30 row identify an **idle, hold or
toggle** instruction. Three of the four already encode the old
value. When an instruction is enabled, the updated value appears
in a physical command and becomes the old value of the next
enabled instruction. The register preserves that logical bit
through all intervening ticks.

This holds at **every generated rank** on a single finite patch
with period-28 west and blank east. The decoder reads every tick.
It needs no return appointment, comparison of the lower half-line
or search for a prepared end date. It uses a one-bit alternating
polarity. The rank locations and when they have settled are
properties of the [growing bank](BANK.md).

## Four cells in the same row

At tick v the register at ray j moves through physical site j−v.
Use these cells, with A at that site and the rest east of it.

```text
offset      0    1    2    3    4
cell        A    ·    U    C    D

raw         R = C OR (U AND D)
old bit       = R XOR (v mod 2)
enable        = U XOR R
toggle        = enable AND (A XOR R)
```

| Enable | Condition | Instruction | Next bit in the current polarity |
|---|---|---|---|
| 0 | U = R | Idle | R |
| 1 | A = R | Hold and emit | A |
| 1 | A ≠ R | Toggle and emit | A |

The fourth column is the majority of A, U and R. If the two
inputs agree, they give the new bit. Otherwise the previous value
wins. The same decoding on the next row, with its own polarity,
gives that new logical bit.

At an enabled tick R is the complement of U. Both the old and
new bit are therefore present on individual cells, in the same
polarity. At v+1 the pair C,D becomes 01. At v+2 the pair holds
two copies of A beside a high cell. The next tick uses that command.
An enabled hold emits a command even though its logical bit stays
unchanged. Idle has no such 01.

## Why it stays current

Let Q be the raw tap on ray j at v−1 and p its incoming pulse on
ray j−2 at v−1. Let M indicate an emission of index v. The
[physical marker equations](BANK_RELAY.md) give

```text
U      = NOT Q
A      = Q XOR p
M      = [(C,D) ≠ 01] AND [Q = C]
M_next = NOT M AND NOT p.
```

The four-cell formula gives R = (NOT Q) XOR M and enable = M.
Substitution gives the one-tick identity

```text
R_next XOR ((v+1) mod 2) = (R XOR (v mod 2)) XOR (M AND p).
```

Only an enabled toggle changes the stored bit. Two enabled ticks
cannot be consecutive. In fact at every sufficiently late tick
the current bit comes from the most recent earlier emission.
At the next enabled tick the previous output has already reached
both physical copies. No caller restarts the register.

The pulse is recoverable from the actions alone. At an enabled
tick it equals the toggle flag. At an idle tick it equals the
complement of the next enable. Thus one period of ternary
instructions recovers the incoming stream. The permanently low
neighbor then gives a pair of adjacent ray histories. Inverting
the left input of Rule 30 recovers the earlier field as in the
[first-emission analysis](BANK_RESPONSE.md). Two different loaded
words must give different local instruction streams at any
higher rank. In particular, a program sensitive to its one
literal input changes the operation at every higher rank. The
change may be between idle and enabled hold.

## The simultaneous machine

Rank i has half-period P = 4 × 2^i. Once settled, the operation
repeats after P ticks and the stored bit complements. Every P
ticks must therefore contain at least one actual toggle.

In a fixed phase modulo four, the current lower logical bits
identify time modulo P. To see this, start with equal phase.
The first latch complements after four ticks, so equality of
that bit forces a multiple of eight. Each additional equal bit
doubles the required spacing. Conversely, starting at any phase,
choosing between time t and t + P at rank i sets the desired bit
while keeping all earlier bits fixed. This recursively realizes
every finite assignment on the same orbit.

Thus four fixed tables per rank give the next local instruction
from only the simultaneous lower latch values. The next state at
each rank is its current state XOR the toggle entry. Induction
gives this transition on every tick of every settled finite prefix.
The current inputs and the old target are all supplied by earlier
physical emissions.

At some phase the toggle table has odd parity. Over P consecutive
ticks the XOR of all toggles is one by complementation. Splitting
by phase lists every lower assignment once in each part, forcing
at least one odd table. Omitting even one input would pair equal
entries and give even parity. Hence each earlier **stored** bit can
switch a higher toggle while all other lower stored bits are fixed.
Both old target values occur in such trials. These trials compare
different ticks on the same orbit.

## Scope and verification

The local transition is autonomous. The tables in this theorem
are inferred from each trajectory and can depend on its row.
The dynamics remain a one-way reversible counter on every settled
prefix. Signals cannot flow to lower ray indices. There is no
general instruction compiler or proof of universality here.

In Lean the namespace is `Rule30.WriteChain.Select.Bank.Latch`.
The index t in the definitions refers to the physical row at
v = t+1. See `update`, `issued`, `fresh`, `previous`, `identify`,
`execute`, `sensitive`, `varied` and `growing`.

```sh
lake build Rule30.CouplerStripeSelectBankLatchResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_latch
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_latch --compiled
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_latch --compiled --deep
```

The optional deeper replay samples rays 30, 118 and 214124 for
164 consecutive ticks starting at 500000. Both rows have the
same finite program and differ at one initial pin. A separate
forward run verifies all four cells, the emitted command, the
intervening retention, the pulse decoder and the action tables.
Columns are physical tick v modulo four. Within each column the
lower logical words are in lexicographic order with the lowest
rank first. A dot means idle, H means enabled hold and T means
enabled toggle.

| Ray | Phase 0 | Phase 1 | Phase 2 | Phase 3 |
|---:|---|---|---|---|
| 30 | T | . | H | . |
| 118 | .. | .H | .. | T. |
| 214124 | H... | H..T | .H.. | ..H. |

Both input settings gave these same tables. Their states differ.
For example the pin changes the instruction at ray 118 on tick
500001 from idle to hold, and at ray 214124 on tick 500002 from
hold to idle. The concrete phases, tables and dates are finite
replay results.
