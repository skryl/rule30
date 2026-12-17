# Two unary fields and a stationary Rule 30 answer

A single 144-phase cyclic tag system reads independent unary fields.
For $0\le b\le a\le n$, the tape empties exactly when $a=b$. A single
encoder takes $n,a,b$ in unary. On the resulting row **01 occurs at
absolute sites 0 and 1 exactly on emptying inputs**. Nothing steers the
evolution after initialization. The two fixed backgrounds have period
155 on the left and 1 on the right.

The inputs have unbounded width. Even on this promise, a finite
automaton cannot decide the answer by scanning the initial tag tape.
The decoder has a limitation of a different kind. A computable bound
on the successful run length is built into the patch. The mechanism
does not detect arbitrary halts with unknown running time.

## The source and its two fields

Use the [Abacus](../abacus/README.md) compiler on four instructions.
In state 0 divide by two if possible and go to 1. Otherwise go to 2.
In state 1 divide by three if possible and return to 0. Otherwise go
to 3. In state 2 stop if division by three fails and go to 3 on
success. State 3 doubles the amount forever. In this amount encoding,
the machine tests equality of the exponents of two and three.

Let $u$ be a nonempty mask of length $h$ with $c>0$ ones. The construction
below will select it using $n$ only. Put

$$
T=6^{h+2(n+1)},\qquad M=3^{n+1}(n+1).
$$

Strip all factors of six from $c$. Set $R=3^{n+1}$ if the remainder
is odd and $R=2^{n+1}$ otherwise. A packet is six data tokens and
occupies 144 bits. It emits three work tokens. A dormant packet has
144 zeros and emits nothing.

* The left field has $h$ groups, each of $M$ packets. Each group
  selected by $u$ begins with $Ra$ active packets. The rest are dormant.
* The right field has $T$ packets, the first $T-cRb$ active. Append
  the two-bit end token.

The first pass generates three times $V=T+cR(a-b)$ work tokens.
The second pass consumes these and enters state 1 with amount $3V$.
It proceeds to state 0 with $V$. On equality the machine makes a
fixed number of simultaneous divisions and reaches one. Its stop
routine drains to a single one at the last phase and finally empties.
For $a>b$, the choice of $R$ ensures that after removing common
factors of two and three from $cR(a-b)$, the result is divisible by
exactly one of the two primes. There are fewer common factors than
in $T$, so adding $T$ preserves that property. The machine eventually
doubles forever.

The left field depends only on $n,a$, and the right field only on
$n,b$. For fixed $n$, the $n+1$ left fields are pairwise distinguishable.
Given $i<j$, use the common right field $b=i$. The first tape
empties, the second runs forever. This lower bound concerns the
initial **tag words**. It makes no claim about finite automata on
the much larger Rule 30 patches.

## The physical read

Let $m$ be the exact number of pops on equality for this choice of
$n,h$. Set $k=3m+2$ and retain the entire [Queue](../../compass_queue/overview/README.md)
half-row starting at tap $k$. The Queue strobe ages of the inputs
with fixed $n,b$ differ from the reference input $(b,b)$ by

$$
dS,\qquad S=\sum_{i=0}^{h-1}u_i Q^i,\qquad Q=8^{144M}.
$$

Here $d=0$ on equality and $0<d\le 2Q$ otherwise. The [mask
construction](../../compass_queue/mask/README.md) supplies $u$ and an offset $z$
so that on the bare panel tap $k$ is high at age $A=2^{k+2}+z$
and low at every $A+dS$ for $1\le d\le 2Q$. This remains valid
with $k$ depending on $h$ since $Q^h\le 2^k$. Search enumerates
finite masks and offsets together. It only examines the bare Rule 30
panel for the chosen width. It never runs the source to find a mask.

The [stationary reader](../../compass_queue/station/README.md) samples at strobe
$A$ minus the launch age of the reference input. The capture time
uses $n,b$ alone. **The initial left patch also uses the actual input's
boundary history** up to the tick before capture. It compensates for
that history so that at capture the entire half-row strictly left of
the selected site agrees on all inputs with those $n,b$. A separate
single-cell comparison proves that flipping only the selected cell
at capture reverses the subsequent alarm verdict.

On both branches there are physical witnesses for every Queue pop of
the first two passes, including the reading of the generated work
tokens, before capture. On equality the witnesses continue all the
way through the last pop and the terminal Queue event. Its endpoint
is at age $2^k$. The same moving ray that is high at that endpoint
later gives the stationary reader its bit. A high at $2^k$ by itself
is ambiguous, since even live inputs pass through that absolute panel
age. The later read tests the age shift of the initial fields and
does not require the terminal event to trigger it. No unlimited
simulation on the live branch is claimed below the cut.

## Verification

Import [CompassSieveCode](../../../Rule30/CompassSieveCode.lean) in namespace
`Rule30.Rotor.Front.Pair.Compass.Sieve`.

* [Arithmetic](../../../Rule30/CompassSieveArithmetic.lean) and
  [Machine](../../../Rule30/CompassSieveMachine.lean) prove the valuation test.
  [Words](../../../Rule30/CompassSieveWords.lean) and
  [Program](../../../Rule30/CompassSieveProgram.lean) give the ordinary tag
  reduction and `sourceTest`.
* [Shift](../../../Rule30/CompassSieveShift.lean), [Plan](../../../Rule30/CompassSievePlan.lean)
  and [Capture](../../../Rule30/CompassSieveCapture.lean) prove the positive shift,
  termination of search, actual read and single-cell comparison.
* [Travel](../../../Rule30/CompassSieveTravel.lean) proves `Path.traverse` and
  `Path.drains` for arbitrary Queue tables.
  [Drain](../../../Rule30/CompassSieveDrain.lean) and
  [Consume](../../../Rule30/CompassSieveConsume.lean) instantiate these on the
  actual board. The final theorems `exact`, `time` and `noSummary`
  cover the alarm, first occurrence and finite-state obstruction.

~~~sh
lake build Rule30.CompassSieveCode
python3 -m unittest discover -s tests -p test_compass_sieve.py
make orbit_fast
python3 -m research compass_sieve --replay
~~~

The raw full-size capture is computationally infeasible. The replay
checks the actual tag table with a supplied mask of one bit. At
$n=1$, both equal cases take 7,394,832 pops. The unequal case reaches
the doubling loop. A **separate small Rule 30 check** exercises the
physical offset search and stationary read with the one-entry copy
table and one-bit tapes 0 and 1. It uses tap 5, ray −21 and offset 2
above age 128. Both inputs reach a high on that ray at age 32.
At tick 8,000, site 68,750 reads one only for input 0. The first 01
at the output appears at tick 179,891 on that input. The other run
is silent through tick 179,955. Flipping only the captured cell
reverses these two finite observations.
