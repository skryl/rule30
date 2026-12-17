# Two moving columns on the Canal wall

A computational certificate constrains the eastern neighbor of two
moving columns that follow the [Canal wall](../overview/README.md).
The result is independent of any assumptions on the input tape.
The search is in [C++](../../../native/watch_head_canal_rigidity.cpp). A second
[checker](watch_head_canal_rigidity.py) validates the implications
directly in Python. **The full certificate has no Lean audit yet.**

Let F(t,r) be the site r+t of the ordinary Rule 30 row at time t.
Index the period-533 field B by increasing site so that B(i) is
`WALL[−i mod 533]` from [the original construction](../overview/watch_head_canal.py).
Suppose that for every t in the inclusive interval [A,D],

~~~text
F(t,r−2) = B(p−40t−2)
F(t,r−1) = B(p−40t−1).
~~~

Then every t from A+243 through D−296 satisfies

~~~text
F(t,r) = B(p−40t).
~~~

Both margins are sufficient. Neither is asserted optimal. The result
allows arbitrary cells to the east. It constrains a **moving** interface.
The actual Lane alarm reads the same two **absolute** sites each tick.
A quiet receiver need only avoid its alarm word. It need not reproduce
two moving background columns.

## Consequence for a reversing Queue tap

Apply the extension k times. On ray r−1+k the required interval is
[A+243k, D−296k]. The two previous rays supply the hypothesis at
each step. Along these rays the phase advances by −40 modulo 533.
The 533 possible blocks of 22 samples have no complementary pair.
Twenty-one samples do admit complements, starting at times 225
and 292 in the phase-zero trace.

If that ray reverses after H ticks at every time, as a calibrated
Queue tap does at its strobe, one must have

~~~text
D < A + 539k + H + 21.
~~~

Otherwise both a 22-sample block and its complement H ticks later
would lie in the constrained interval. Thus no such pair can remain
intact forever immediately west of the tap or at any fixed distance
farther west. This complements the [absolute return bound](../reverse/README.md).
It does not preclude a different signal path or a different field.

A [separate Lean proof](../diagonal/README.md) gives a sharper
bound when the tap is adjacent, and an independent phase obstruction
for every clock whose period is indivisible by 533.

## How to audit the certificate

Run `make canal-rigidity` on a little-endian machine with a C++17
compiler supporting 128-bit integers. The target removes the temporary
43 MiB binary after checking. To keep it for inspection, use

~~~sh
g++ -O3 -std=c++17 native/watch_head_canal_rigidity.cpp -o /tmp/canal_search
/tmp/canal_search /tmp/canal.bin
python3 -m research watch_head_canal_rigidity /tmp/canal.bin
~~~

The search stores each phase and eastern prefix as a vertex. A directed
edge represents one possible Rule 30 tick, with two further eastern
bits as witnesses. The search prunes a vertex if no possible predecessor
or no possible successor survives. It then extends every surviving word
by one bit. The low four bits of an edge encode the subset of the four
possible witness pairs. Each extension consumes one witness bit and
adds a fresh one. At width 60, phases 95, 177 and 377 still allow
disagreements. At width 69 all have been excluded.

The proof checker needs no knowledge of that algorithm. A node forbids
one prefix in one phase provided the interval extends far enough before
and after the current tick. Its four allowed inferences are the same as
the [general coast rules](../../../Rule30/CompassQueueFlareCoastRules.lean).

1. Check an immediate contradiction with the two background updates.
2. Rule out both one-bit extensions.
3. Rule out all four successors obtained by appending two bits before
   applying the moving rule to the word.
4. For each possible pair above the word, reconstruct the unique
   predecessor from right to left and rule it out.

Each citation must point to an earlier node, cover a prefix of the
required word and fit the available time interval in the right phase.
The checker finally requires a one-bit exclusion of the wrong value in
every phase. The 54,773,486 trie entries yield 809,924 proof nodes.
The reference binary has 45,355,744 bytes and SHA-256
`3c11f42958ea4ebafded9af536500a9bf5060704379fd152a0fa8352491f6b38`.
