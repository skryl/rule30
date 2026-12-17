# Read a generated row and launch a continuation

A row of any length on the original five-rule Bobbin queue can select
between two arbitrary continuations. Every input is copied as X/Y and
its complement. Every sweep complements each register until the chosen
release sweep n. The contents **at release** decide the continuation.

* A one-hot address selects a bit in any nonempty row. Each extra
  entry costs exactly 50 initial binary cells, regardless of n or
  either continuation.
* Four entries suffice for any Boolean function of two generated
  operands. Only constants, copies and complements of the two supplied
  bits are installed. All sixteen functions have the same width and
  the same operand dates for fixed n and destinations.

The [decoder](../../../Rule30/ForwardLoomBobbinCrossDecode.lean) reaches the
chosen residue FIFO and write cursor after n+8 sweeps. After n+9,
the entire binary queue and phase agree with a fresh run after it
has read its chosen input. This agreement persists for every later
command. The destination tapes can have unequal lengths. Either can
be empty or run forever.

## Example

Start with data `00101` and release after three complements, so the
data then read `11010`. Select `10000` on zero and the empty tape on
one. Both runs reach the release sweep at command 7,510.

| Address, zero-based | Data command at release | Bit | Destination |
|---:|---:|---:|---|
| 2 | 9,667 | 0 | `10000` repeating at command 16,615 |
| 3 | 9,717 | 1 | Empty by command 16,790 |

```sh
python3 -m research forward_loom_bobbin_cross 3 00101 10000 '' --index 2
python3 -m research forward_loom_bobbin_cross 3 00101 10000 '' --index 3
python3 -m research forward_loom_bobbin_cross 3 00 10000 '' --gate 8
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_cross.py'
lake build Rule30.ForwardLoomBobbinCross
```

In the third run gate 8 tests AND on the generated 11. Gate bit
`2*A+B` is the destination choice, numbering from the least
significant bit. No run requires an edit or an observer to branch.

## Crossing two records

Use the residue encoding in [Release](../release/README.md).
A term contains the ten records `A B 111 a b 222`. Here A, B are X/Y
inputs and a, b their complements. A term matches if A is X and B
is Y. At the two entering cursors 1 and 2, the four cases are

| Input pair | Output after two sweeps |
|---|---|
| XX | `33333` |
| XY | `42333` |
| YX | `33333` |
| YY | `33333` |

Each term restores both entering cursors. This allows a row of terms
in order, with one shared decoder. On the third sweep every ordinary
term erases itself with no cursor change. At cursor zero a match
emits `231` and moves the cursor to three. All later ordinary terms
still disappear.

The general theorem assumes **at most one match** at release. The
two [compilers](../../../Rule30/ForwardLoomBobbinCross.lean) meet it by design.

* For an address, set the first field to reach X only at the chosen
  index, with every other first field reaching Y. The second fields
  carry the independent data bits. Thus only the chosen row entry
  can match.
* For a Boolean gate, allocate a term to each of 00, 01, 10, 11. For
  an enabled assignment (u,v), put `A != u` and `B == v` in that
  term. These are individual copies or complements. For a disabled
  assignment put A in both fields. After any number of complements
  the enabled term matches exactly on its assignment and a disabled
  term cannot match.

## Layout and proof

Prepare the two [timers](../cubic/README.md) with one
and four pulses around the middle

```
decoder banks ++ 11 ++ all terms ++ 22111
```

For odd n swap the constant digits 1 and 2 of the middle before
substituting the input fields. On earlier sweeps the entire middle is
renewed, exchanging digits 1 and 2. In each term the phase-two heads
at offsets 2, 7, 27 and 32 read the two data bits and their complements.
[Read](../../../Rule30/ForwardLoomBobbinCrossRead.lean) proves these command
equalities. [Run](../../../Rule30/ForwardLoomBobbinCrossRun.lean) proves the
whole raw page, its dates and the installation size. For k terms and
H high bits in the two destination tapes together, an upper bound
in binary cells is

```
10*(70*floor(n/2)^3+5) + 25 + 5*(71*(5*H+8) + 7 + 10*k).
```

At release the leading pulse and the two guards place the terms at
the two cursors above. After the third sweep the suffix is either
empty with cursor two, or `231` with cursor zero. The latter disappears
over subsequent sweeps. The [terms](../../../Rule30/ForwardLoomBobbinCrossTerm.lean)
force the following seven cursors at the decoder.

| Match | Incoming cursors | Final cursor |
|---|---|---:|
| No | 1, 0, 0, 2, 2, 2, 2 | 2 |
| Yes | 1, 0, 0, 0, 1, 2, 3 | 3 |

The [four packets](../../../Rule30/ForwardLoomBobbinCrossPacket.lean) use
the [switch decoder](../switch/README.md) with these
histories. Each packet supplies one key digit on its own history and
disappears on the other. The eighth sweep consumes the selected key
and produces the prescribed state.

In `Rule30.ForwardLoom.Bobbin.Fifo.Cross`, `lookup` gives the indexed
read, `dispatch` the gate, `continuation` the raw agreement and `exit`
the equivalence of exhaustion. The initial address and deadline are
chosen at installation. This is a single read. It consumes the banks
and gives no indefinitely reusable conditional jump or Rule 30 alarm.

## Limit on direct nesting

[Budget](../../../Rule30/ForwardLoomBobbinCrossBudget.lean) applies to both this
decoder and the one-slot switch. Let H count pending highs in the
initial FIFO and h the highs of either destination. Each destination
high needs at least one key digit, and each key digit takes at least
49 initial residues. With the overhead, `H ≥ 49h + 2`. This bound
also holds for the unselected destination.

The theorem `budget` therefore gives `24 H + 1 ≥ 49^k (24 h + 1)`
across k direct jumps from one complete installation to the next.
Theorem `finite` rules out an infinite chain of these jumps, including
a cycle. The bound says nothing about continuations that regenerate
controls by a different mechanism or exploit a partly processed tape.
