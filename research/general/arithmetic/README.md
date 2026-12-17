# A three-state transducer and a growing clock in Rule 30

These results give two explicit ways to study unbounded computation. One translates the fixed-site halting test exactly to a question about digits. The other shows a nonlinear gate starting an endless sequence of internal clock doublings. A universal source machine still needs a simulation invariant and a proof of halting equivalence.

## A single transducer with a fixed input tail

[Diagonal.lean](../../../Rule30/Diagonal.lean) starts with any finite string of digits 0, 1, 2, 3. Append `00220022…`, following the absolute positions of the digits, so position $i$ after the finite prefix is 0 for $i \bmod 4 < 2$ and 2 otherwise. Call this infinite tape $u$.

For each pass $T$, begin with carry $q=0$. At each digit $x$, emit $y$ from this table and replace $q$ by $y$.

| Old carry | Input 0 | Input 1 | Input 2 | Input 3 | Formula modulo 4 |
|---|---|---|---|---|---|
| 0 | 0 | 3 | 2 | 1 | $-x$ |
| 1 | 1 | 2 | 3 | 0 | $x+1$ |
| 2 or 3 | 3 | 2 | 1 | 0 | $-x-1$ |

Each row is a permutation, so the old input is recovered from adjacent output digits. Carries 2 and 3 always act alike. Every finite prefix evolves independently of the suffix.

Encode digit $2a+b$ by the pair of bits $(a,b)$ in [Commands.assembly](../../../Rule30/Commands.lean), with no further data on the right. A string of length $L$ uses $28L$ initial sites between the same period-28 left tail and a blank right tail. The circuit's only input is this initial row.

If $T^n(u)_t=2a+b$, the physical Rule 30 row at tick $n+t$ contains $(a,b)$ at sites $n-t-1,n-t$. This is `spaceTime`. In particular, site zero is

* the low bit of $T^n(u)_n$ at tick $2n$,
* the high bit of $T^{n+1}(u)_n$ at tick $2n+1$.

`stationary` and `detector` extend this to any fixed finite marker starting at a nonnegative site. A construction reducing a universal program to this digit test would transfer to Rule 30 under fixed periodic tails. A test checking only sparse times would still have to exclude all other hits.

### How much control survives across a cut?

At a fixed cut after digit $d$, each pass hands one of three carry states to the remaining suffix. [Sections.lean](../../../Rule30/Sections.lean) proves that **every two different finite carry histories act differently** as functions on the remaining tape. The three transformations generate a free monoid. For histories of length at most $n$, $n+1$ suffix digits suffice to distinguish the actions.

The proof runs the inverse on `3000…`. Each inverse pass moves the final 3 one place and cycles the carry class directly behind it. This identifies the outermost transformation. Cancelling that transformation and repeating proves faithfulness. This proof can use a different test for each pair of histories.

`distinguish` connects the statement to ordinary physical runs. If two equal-length prefixes produce different carry histories of length $n$, a **common** suffix of $n+1$ digits can expose a difference at one of the predicted physical pairs. This is a test across two initializations. Which carry histories can occur in one orbit, and how to implement a reusable controller that consumes them, remain separate questions.

## A nonlinear branch into a growing circular word

Work in a different encoding and measure coordinate $j$ at physical site $j-t$ on tick $t$. Write $z_j(t)$ for that bit. Suppose that from tick $s$ onward two neighboring columns are identically zero and a periodic word $w$ of width $p$, respectively.

[ZeroReturn.lean](../../../Rule30/ZeroReturn.lean) proves the following return law.

1. Starting at $(0,w)$, advance adjacent words $(a,b)$ to $(b,c)$ by solving
   $$c(t+1)=a(t)\oplus(b(t)\lor c(t)).$$
   When $b$ contains a 1, it resets the next bit, giving a unique circular solution. The real column settles within $p$ additional ticks regardless of its initial bit.
2. Stop when the second word is zero. The distance $d$ is at most $4^p$. The final pair is $(v,0)$, and the map $w\mapsto v$ permutes all $p$-bit words. A predecessor can be reconstructed as $(b(t+1)\oplus(a(t)\lor b(t)),a(t))$, which rules out a repeated pair before the stop.
3. The next column takes a running XOR of $v$. Its starting phase is already in the physical orbit. If $v$ has odd parity the column complements after $p$ ticks, yielding a $2p$-tick clock. Otherwise it repeats after $p$ ticks. The next round starts $d+1$ cells farther along the same orbit.

The main results are `event`, `State.Ready.forever`, `State.Ready.grows` and `State.Ready.doubles`. A persistent disagreement with the periodic left background forces widths past every finite bound. In particular, odd-parity events recur indefinitely. Here a width is a certified period and need not be the shortest period.

[GrowingGate.lean](../../../Rule30/GrowingGate.lean) gives an explicit two-bit dispatch. Repeat `11100000` on the left, aligning the next copy with site 0. Put `111A0B001` at sites 0 through 8. The right continuation can be arbitrary. From tick 10 onward, $z_8$ follows `11100` for $A\lor\neg B$ and `00011` otherwise.

| A B | Result | First proven complement under a 5-tick shift | Next complement under a 10-tick shift |
|---|---|---|---|
| 0 0 | Can stay on the unmodified ether if the right tail continues it | | |
| 0 1 | Starts at $j=8$ | $j=83$, every $t\ge380$ | $j=106$, every $t\ge600$ |
| 1 0 or 1 1 | Forces a delayed start at $j=16$ | $j=91$, every $t\ge390$ | $j=114$, every $t\ge610$ |

The branch changes the internal schedule. The output is still a growing clock. The argument supplies neither arbitrary conditional updates on an unbounded data structure nor a fixed-site halt signal.

## Scope of the arithmetic obstruction

[Arithmetic.lean](../../../Rule30/Arithmetic.lean) rules out a particular streaming multiplier design. A strip of $m$ cells moving one site right per tick has unitriangular updates controlled by the two cells on its right. Repeating any fixed control packet $2^m$ times acts as the identity. Thus a fixed pair of input packets for 0 and 1, read least significant bit first, cannot multiply all binary words by an odd number greater than one and add a constant. This includes the accelerated odd Collatz step $x\mapsto3x+2$. It leaves open growing workspace, different encodings and other geometries.

## Build

From the repository root, with the five sources under `Rule30/`, run

```sh
lake build Rule30.Arithmetic Rule30.Diagonal Rule30.Sections Rule30.ZeroReturn Rule30.GrowingGate
```
