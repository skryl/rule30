# A diagonal obstruction for fixed eight-phase tables

There is a [single two-counter interpreter](../bobbin_universal/README.md)
U with 719 labels and entry 3. Let H(n) mean that U halts on counters n
and 0. The Lean proofs give explicit counterexamples to two kinds of
proposed machine for H.

* **Recognizing nonhalting by halting.** For every finite two-counter
  machine D with a designated entry, there is a valid input on which
  D halts **if and only if** H(n). On this input D therefore fails to
  recognize the complement.
* **Deciding by a final answer.** Allow any designated Boolean function
  of D's final label and the test X = 0. For every such D and answer
  function, there is a valid input on which D either runs forever or
  returns a wrong answer to H(n).

Both statements hold for input counters (n,0) and for (2^n,0).
All counterexamples can be taken among the [valid numbers](../../../Rule30/DoubleRelayBobbinDiagonalValid.lean)
that encode finite programs started at label zero, with their second
counter zero. The two claims may have different witnesses.

## Consequences for eight phases

The same two obstructions hold for tape exhaustion in each of three
fixed eight-phase cyclic tag programs, and for the corresponding moving
Rule 30 observer on blank exteriors. The decision machine receives n
or 2^n in its first counter. Each predicate below includes the indicated
encoding of n.

| Predicates in `Diagonal` | Encoding |
| --- | --- |
| `binary`, `binaryRow` | [Expanding array](../../double_relay_bobbin_track/overview/README.md) loaded with U and (n,0). |
| `twin`, `twinRow` | [Twin](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean) loaded with U and (n,0). |
| `script`, `scriptRow` | [Short script interpreter](../bobbin_script/README.md) loaded directly with the [table and state recovered from n](../../../Rule30/DoubleRelayBobbinUniversalRecover.lean). |

[`track`](../../../Rule30/DoubleRelayBobbinDiagonalTrack.lean) and
[`compact`](../../../Rule30/DoubleRelayBobbinDiagonalSource.lean) give the
raw input statements. [`powerTrack` and `powerScript`](../../../Rule30/DoubleRelayBobbinDiagonalSource.lean)
give the exponentiated versions. All six predicates share the same
source semantics on valid inputs. The general transfer condition
`Models` requires a machine-independent predicate g with

    g(number(p,s))  ↔  p halts from s

for all finite source programs p and states s. No computability theorem
about other machine models is used. A reduction to this two-counter
interface from another definition of computability would be a separate
result. The physical observer here is the existing moving Queue report.
The argument gives no continuously armed stationary detector.

## How the program asks about itself

Suppose D starts on a natural number and must halt exactly when H is
false. Construct a [new program Q](../../../Rule30/DoubleRelayBobbinDiagonalCore.lean)
by concatenating an arithmetic preparation routine with D. Its first
instruction has address zero. Its entry increments the empty workspace
and the next instruction decrements it, leaving it empty and jumping
into preparation.

Let P be the ordinary [unary-field encoding](../../../Rule30/DoubleRelayBobbinUniversalDefs.lean)
of the complete finite table Q. Run Q on (2^P,0). It need not contain
P in its instructions. The input supplies it. The preparation routine
reaches first counter

    n = 7^P · 11^(2^P)

and second counter zero. This n is exactly the input number of U
encoding Q at label zero on (2^P,0). Therefore U on n halts precisely
when Q on its self-input halts, and Q on its self-input halts precisely
when D on n halts. This contradicts the proposed complement behavior.

The [preparation routine](../../../Rule30/DoubleRelayBobbinDiagonalPrepare.lean)
works on prime exponents. Initialize the exponent of 11 to one.
Each time a factor of 2 is consumed, add a factor of 7 and double
the exponent of 11 using the exponent of 5 as scratch. The resulting
table uses only ordinary increments and conditional decrements through
the [quotient compiler](../../../Rule30/TwoQuotientCompile.lean).

For a total proposed decider, [redirect its halt labels](../../../Rule30/DoubleRelayBobbinDiagonal.lean).
A positive answer goes to an infinite increment loop. A negative answer
goes to halt. The choice is made by a single conditional decrement at
the old halt label. [The linking proof](../../../Rule30/DoubleRelayBobbinDiagonalJoin.lean)
preserves every earlier step, including an unbounded run.

To support a proposed decision machine expecting (2^n,0), the
[193-label front end](../../../Rule30/DoubleRelayBobbinDiagonalRaise.lean)
converts 7^P · 11^x into 2^(7^P · 11^x). It starts the exponent of 2
at one and multiplies that exponent by 7 or 11 for each factor removed.
[The power proof](../../../Rule30/DoubleRelayBobbinDiagonalPower.lean) uses
only inputs of that particular form. It makes no assumption that
arbitrary raw naturals can be exponentiated by a two-counter machine.

## Check

```
lake build Rule30.DoubleRelayBobbinDiagonalSource
```

The proofs quantify over every finite decision table and its designated
entry. They construct witnesses symbolically. Expanding their encoded
self-inputs as actual arrays would require enormous storage.
