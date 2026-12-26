# A computed zero test runs a two-register program

A single physical orbit counts a word, adds a dot product and then
performs a finite list of two-input operations. For each operation,
two actual cells supply the arguments and two later cells supply the
results. The [physical step theorem](../../../Rule30/SuccinctBalanceCheckPairRead.lean)
covers every prefix of the same programmed orbit. No observer
supplies an intermediate value.

## Inputs and coordinates

Let w have m bits and let x and y each have k bits. Define

~~~text
L = m + ((−m) mod 7)
K = weight(w) + sum over j of x[j] y[j]
A = [K > 0]
R = 5058 + 3533k
T = 3163 + 488L + 2636k
~~~

All layouts below have a blank western tail and the same 35-site
periodic eastern tail from site 19 + 715(m+6) onward. A ray r means
ordinary site t+r at time t. The [counter](../../../Rule30/SuccinctBalanceCheckLaunch.lean)
pads w with low bits and installs the k multiply and add operations.
The [socket theorem](../../../Rule30/SuccinctBalanceCheckSocket.lean)
also allows an arbitrary list of the underlying write and charge
operations in place of the dot product.

At T+453 a positive count and a zero count produce different incoming
pairs. [One more tick](../../../Rule30/SuccinctBalanceCheckFront.lean)
writes A followed by zero on rays −R and −R−1 while preserving a
prescribed finite continuation. The same continuation works for
both outcomes.

## Six sites carrying two bits

At time T+454, read six sites westward starting at T+454−R.
They hold A, 0, 1, 1, B, 0 where B is a separately supplied bit.
Number a Boolean table g from 0 through 15. Its output at (a,b) is
bit a+2b of g, numbered from the low end.

| Operation | New first register | New second register |
|---|---|---|
| Even number of high table entries | g(a,b) | b |
| Odd number of high table entries | g(a,b) | 0 |

The eight tables in the first row are exactly the affine functions
of a and b over the two-element field. For example 6 gives XOR, 5
complements a, 9 gives equality and 10 preserves a. Table 8 gives
AND and clears the second register.

A turn lasts two ticks and moves the six-site window one site west.
Its three incoming cells form a [shielded command](STRIDE.md).
An instruction uses between two and ten turns. The
[certificate](../../../Rule30/SuccinctBalanceCheckPairText.lean)
checks the same commands across all four inputs, including the
guards that remove dependence on the rest of the row to the east.
The [composition proof](../../../Rule30/SuccinctBalanceCheckPairChain.lean)
ensures these commands can be concatenated without an intervening
reset. For a prefix taking N turns the raw registers are at

~~~text
t = T+454+2N
i = T+454−R−N
sites i and i−4
~~~

For a whole program taking M turns, the [installation](../../../Rule30/SuccinctBalanceCheckPairProgram.lean)
starts at −R−5−3M. With w = 0, x = 1 and y either zero or one,
the first pair appears at tick 9669 and site 1078. Both AVX backends
checked all sixteen tables on each input pair and tested 64 copies
of 6,5,9,10 followed by 8. The 257th operation finishes at tick 11735.

The [six-site search](dot_pair.cpp) traverses simultaneous images of
the four possible initial states. It found 2,504 reachable images
and 40 maps returning to standard form. It selects a shortest positive
command string for each requested map. The search count is specific
to these guards and encoding. Lean verifies the selected maps.

## What each initial cell needs

For fixed input lengths, B and program, every initial cell depends on
at most one bit of w, x or y. On the western supply number positions
from site −2 westward. The [disjoint slots](../../../Rule30/SuccinctBalanceCheckPins.lean)
for x[j] and y[j] start at 2838+3533j and 4364+3533j. Each is 763
cells long. The [address calculation](../../../Rule30/SuccinctBalanceCheckAddress.lean)
also treats the 715-cell population slots and the unused tails.
The two-register version is `PairGate.single` in the physical step
theorem. A cell may use a constant, the selected bit or its complement.

The western command field is computed from the prescribed program
using the inverse of the local update. It can depend on earlier
commands. The input locality result does not apply to changes in
the program itself. The program and two bits of state are finite.
The observer knows the instruction lengths. This gives no new
general lower bound for explicit prediction and no intrinsic halt.

## Three related layouts

The following layouts share the count computation. Each uses its own
initial row.

* [Reordered reads](../../../Rule30/SuccinctBalanceCheckCompute.lean)
  use five stored bits G,Z,U,V,W. At offsets 0, 193 and 277 from T
  the outputs are Z XOR G, V XOR (G AND U), and W XOR the selection
  of U when G AND Z holds or V otherwise. At offsets 477 and 479
  ray −R−34 first gives the complement of U XOR the first choice,
  then U XOR the second. The choices are Z,G on zero and G,Z on
  positive. At offset 481 ray −R−35 consumes the first reply.
  The [later gates](../../../Rule30/SuccinctBalanceCheckRelay.lean)
  continue indefinitely, with tables determined by the evolving row.
  The western patch starts at −R−36.
* [Four independently chosen unary tables](../../../Rule30/SuccinctBalanceCheckFour.lean)
  start with A at T+481 on ray −R−40. The high pair of bits in
  the program byte gives the first table, with value 2·lo+hi.
  Each instruction waits for a low guard and then takes two ticks.
  The same waits and both entries are certified on both count
  outcomes. The result appears on ray −R−52 after eight ticks plus
  the four waits. The patch starts there. The [search](dot_search.cpp)
  uses three 37-bit panels and sixteen free cells. Its two backends
  return identical certificates for all 256 programs.
* [Arbitrarily many unary tables](../../../Rule30/SuccinctBalanceCheckScroll.lean)
  take four ticks and two westward sites each. After j instructions
  the answer is at T+454−R−2j, with its western neighbor low.
  For n instructions the patch begins at −R−1−6n. Both backends
  tested 1,026 instructions on each count outcome.

## Reproduction

~~~sh
make orbit_fast preload_fast
g++ -O3 -std=c++17 research/general/complexity/dot_pair.cpp -o /tmp/dot_pair
g++ -O3 -std=c++17 research/general/complexity/dot_search.cpp -o /tmp/dot_search
for engine in avx512 avx2
do
  /tmp/dot_pair "$engine"
  /tmp/dot_search "$engine"
  python -m research.general.complexity.dot_program --backend "$engine" --all
done
RULE30_PROGRAM_WIDE=1 python -m unittest tests.python.general.test_complexity_dot_program
lake build Rule30.SuccinctBalanceCheckPairRead
~~~
