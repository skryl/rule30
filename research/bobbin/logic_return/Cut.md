# An autonomous register ending inside a copy

How much control does a register have if the final copy is cut anywhere
and there is no separate program? Its low digit can actually steer a
second low-digit test. There is a sharp restriction on the third one.

Consider FIFO states with cursor p and high positions

```text
U U ... U  U[:t]
  N copies
```

The cursor shift of U is its number of 3s modulo five. A nonzero shift
makes the next cursor depend on N modulo five. Call this a pressure
event and measure its mass by the number of highs emitted by one copy.
The empty output carries no new register. A zero shift gives a neutral
sweep, even if the final partial copy changes the cursor.

**The native check finds at most two consecutive pressure events of
positive mass at most five**, allowing any number of neutral sweeps
before or between them. The code allows all five cursor positions, every
terminal cut, and any exact power reduction after every sweep. The unit
can change at every sweep. There is no bound on its length in the input,
on the initial copy count, or on neutral duration. A larger pressure
event, a second register or an independent control word can leave this class.
The result does not rule out a longer division sequence using any of them.

## One sweep

[Cut.recut](../../../Rule30/BobbinLogicReturnCut.lean) proves the update
law in Lean. At a pressure event set e = 5 and write N = 5n + a.
At a neutral sweep set e = 1, n = N, a = 0.

* Emit e full copies at p to obtain V. They restore p.
* Emit the remaining a copies and the partial copy at p, giving
  cursor q and a fringe Z. This fringe is a prefix of V.
* If V is exactly k copies of B, the result at q has kn plus
  floor(|Z|/|B|) copies of B and a final cut at |Z| modulo |B|.

Taking k = 1 always works for nonempty V. The proof covers any other
exact choice. In particular a full fringe moves into the count.

For a sharp example begin at p = 0 with U = 32 and a whole number of
copies. The first output from a single copy is 2. Five copies emit
23401. The new unit has shift one and emits five highs, so the next
sweep is also a pressure event. If N = 25n + 5b + a, the first two
write cursors are a and a + b + [a ≥ 2] modulo five. All 25 ordered
pairs occur.

## Why a finite native check suffices here

If one copy emits W and shifts by d ≠ 0, then V consists of W and its
four translates by d, 2d, 3d and 4d. [The C++ checker](cut.cpp)
starts at each such V for every W of length 1 through 5. It allows every
following cursor and cut even when they cannot be produced by a real
first sweep. It then follows the neutral law. At cursor 4 the alphabet
0124 is closed and at cursor 0 the alphabet 012 is closed. All prefixes
and all power roots of either remain neutral in their respective regimes.
Resource guards abort the check if they are hit.

| Observation | Count |
|---|---:|
| Bulk, cursor and cut seeds | 1,855,500 |
| Distinct possible next small pressure states | 502 |
| Edges from these states to a further small pressure | 0 |
| Maximum neutral traversal depth encountered | 9 |
| Largest unit visited | 55 |

Of the 502 states, 500 are translated progressions of length five
with arbitrary nonzero step, cursor and cut. Both exceptions use
30330012, at cursor 4 with cut zero and at cursor 3 with cut four.
Trying all five next digits at all 502 states leaves no edge. This
finite enumeration is a native result. Lean certifies the general
update law independently.

```sh
lake build Rule30.BobbinLogicReturnCut
g++ -O3 -std=c++17 research/bobbin/logic_return/cut.cpp -o /tmp/cut
/tmp/cut
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cut
```
