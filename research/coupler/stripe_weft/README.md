# A reusable two-cell instruction and a choice of counter inputs

A [comparison bank](../stripe_bank/) holds a program, one data bit
and a [countdown](../stripe_dock/). Choose any finite program and
counter size before choosing either comparison address. At the
arrival, a pair of control bits loads one instruction, changes two
data bits, then returns to zero. The next instruction uses those new
data bits. At the end, either data bit can drive a real change in
the motion of two cells. Every step is ordinary Rule 30 on a finite
patch surrounded by zeros.

## Two ticks per instruction

Read four consecutive cells with the window moving one site west at
each tick. The two left cells are the controls, followed by accumulator
A and latch B. For instruction (u,v) the three consecutive views are

```text
0 0 A B
u v A (A OR B)
0 0 A′ B′

A′ = u XOR (v OR A)
B′ = v XOR (A OR B)
```

The two neighbors just west of the window supply (u XOR v,v) and
then (u OR v,u OR v). [The inverse construction](../../../Rule30/CouplerStripeWeftChain.lean)
sets both neighbors in advance for each tick independently of the
data. It works right to left, solving for each western predecessor
bit by XOR. [The tape theorem](../../../Rule30/CouplerStripeWeftTrace.lean)
specifies the entire eastern suffix at every prefix. The new pair
appears as literal cells again after two ticks, ready for the
[next instruction](../../../Rule30/CouplerStripeWeftMachine.lean).

A program digit denotes u + 2v. Digits 0 and 1 preserve and invert
A, while digits 2 and 3 set it to one and zero. Thus for any Boolean
operation f on a data bit and a running bit, a data word can be
encoded one digit per bit to compute the serial reduction of f.
[Lean proves this for arbitrary lengths](../../../Rule30/CouplerStripeWeftCommit.lean).
The second lane retains B when A is zero and v is zero. At A equal
to one the same instruction overwrites B with one.

## Timing and two physical outputs

Call the initial target bit X, and the comparison answer C = [a ≤ b].
Site 9 starts high. At the first high on site t+11, wait one tick.
The bank now contains X XOR C at site t+8 and one at site t+9,
where t is the new tick. Both adjacent eastern cells carry C.
The next tick initializes the four-cell window at t+7 with

```text
0 0 NOT(X XOR C) NOT(C)
```

The window then runs west. The control zeros complete the countdown
header in either of two layouts.

* The [first layout](../../../Rule30/CouplerStripeWeftCommit.lean)
  puts the final A at the pin. For X equal to one, the running bit
  starts at C. The three instructions 001 leave it at NOT(C).
* The [second layout](../../../Rule30/CouplerStripeWeftLatch.lean)
  moves the window one site west relative to the header. It requires
  A to finish at zero and puts B at the pin. An initial digit 3 clears
  A and writes (NOT X) AND C into B. Each later 0 or 3 keeps or inverts
  that value, respectively. [This gives a second serial
  computation](../../../Rule30/CouplerStripeWeftRoute.lean) on
  the result of a genuine two-input decision.

After initialization and the instructions, the pin moves one site
west per tick through a countdown of 3m+1 decrements. On each positive
test a local pair first becomes 01 after two ticks. At zero the delay
is four ticks for a low pin, eight for a high pin. The comparison
date, program length and m can all vary independently.

## Returning to the program

For L = 1 + 2 times the number of instructions and P = 24+12m, the
bank has w = P+1+2L bits in layout one and w = P+2L in layout two.
It occupies sites 10−w through 9. Site 10 starts high. Use the
[two fixed packets](../stripe_bank/) with spacing exponent d = w,
or a shorter certified return exponent. Their first cells are at

```text
4 + 12 × 2^d × (2a+1)
4 + 12 × 2^d × (2b+2)
```

Every 6 × 2^d ticks the whole undisturbed bank returns. The silent
row runs the program on (NOT X,0) on every visit forever. With
packets it runs this way for visits numbered 0 through min(2a,2b+1)
inclusive. The next visit loads the changed pair above. The high
one tick before that visit is the first high on its ray. The
[main theorem](../../../Rule30/CouplerStripeWeftResult.lean)
includes every instruction and the countdown on every certified
pass. The default stride exceeds the complete execution time.

The idle returns restore the original data. Only the one selected
visit receives the new comparison. No theorem here sends the
result back into the choice of a later address or preserves a
growing memory through another comparison. The serial instructions
are compiled into the initial patch. Universality remains open.

## Replay

```sh
lake build Rule30.CouplerStripeWeftResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_weft
python3 -m research.coupler.stripe_weft.coupler_stripe_weft 0 0
python3 -m research.coupler.stripe_weft.coupler_stripe_weft 1 0
python3 -m research.coupler.stripe_weft.coupler_stripe_weft 0 0 --program 3 --old 0 --latch
```

[Both example banks](../../../Rule30/CouplerStripeWeftExample.lean)
have kernel-checked d = 11, giving a 12,288-tick stride for every
address. The first two replays have first highs at ticks 12,287 and
24,575, followed by four- and eight-tick releases. The third uses
the latch and gives an eight-tick release. The runner checks both
signal cells every tick until arrival, every control and data
window, each countdown test and all nine offsets around each motion
test. The optional `--limit` increases the search budget for short
returns. Larger exponents make full replay expensive. The proof
does not rely on the replay.
