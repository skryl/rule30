# Repeated X/Y transfers with a generated low bit

A fixed 21-label two-counter machine repeatedly empties one register
into the other. Both register values can be arbitrarily large. Each
return carries a new Y low bit generated on that same Rule 30 orbit.
Changing one written bit changes every later low bit and reverses the
all-time verdict at the same fixed site.

For initial X zero, the machine halts precisely when the binary digit
sum of Y is odd. [Fold.irregular](../../../Rule30/DoubleRelayFoldInput.lean)
proves that the accepted unary inputs have no eventual period.
The encoder supplies a geometric sequence of **upper** transfer
sizes determined from the two inputs. The low bit and the physical
branch outcomes remain live. This is a specific machine with a known
upper schedule. A general two-counter compiler remains open.

## The arithmetic

On entering a pass write X as a and Y as `4n+2b+q`, with b and q bits.

1. Each complete group of four Y debits adds one to X.
2. Once Y is zero, the four possible remainders select either a
   final INC Y or a DEC Y on zero. The new Y is `r = b XOR q` and X is `k = a+n`.
3. If k is zero, DEC Y once. Its positive exit halts and its zero
   exit enters an infinite silent loop.
4. Otherwise each X unit pays two increments of Y. At the next
   entry X is zero and Y is `2k+r`.

The following upper sizes are `k, floor(k/2), floor(k/4), …`.
There are `1+bit_length(k)` writes, including the final decision.
Write T for the Thue–Morse bit, the parity of the binary digit sum.
The final bit equals

```
T(a + floor(Y/4)) XOR (floor(Y/2) mod 2) XOR (Y mod 2).
```

At a equal to zero this is T(Y). [Fold.aperiodic](../../../Rule30/DoubleRelayFoldParity.lean)
uses `T(2n)=T(n)` and `T(2n+1)=!T(n)`. An even eventual period
would halve to a shorter one. An odd period would make neighboring
terms eventually equal, which contradicts the same two identities.

### Ordinary instructions

The [table](../../../Rule30/DoubleRelayFold.lean) uses ordinary positive
decrement and zero-preserving exits. The zero holds give every
remainder five instruction slots. A second X test after the two
payouts detects the end of a transfer. On its positive exit the
temporary debit is restored.

| Label | Instruction | Positive or unconditional | Zero |
|---|---|---|---|
| first | DEC Y | second | keep3 |
| second | DEC Y | third | add2 |
| third | DEC Y | fourth | add1 |
| fourth | DEC Y | save | keep |
| save | INC X | first | |
| keep3 | DEC Y | keep2 | keep2 |
| keep2 | DEC Y | keep1 | keep1 |
| keep1 | DEC Y | keep | keep |
| keep | DEC Y | scan | scan |
| add2 | DEC Y | add1 | add1 |
| add1 | DEC Y | add | add |
| add | INC Y | scan | |
| scan | DEC X | plus | judge |
| plus | INC Y | twice | |
| twice | INC Y | test | |
| test | DEC X | restore | again |
| restore | INC X | scan | |
| again | DEC X | first | first |
| judge | DEC Y | halt | spin |
| halt | HALT | | |
| spin | DEC Y | spin | spin |

[Fold.sim](../../../Rule30/DoubleRelayFoldSim.lean) realizes each continuing
instruction in exactly 13 ticks. Its proof excludes earlier detector
hits through every intervening tick, including the silent loop.
[debit, credit and restart](../../../Rule30/DoubleRelayFoldTransfer.lean)
give the intermediate states at arbitrary register values. After i
complete Y groups they are `(a+i,4(n-i)+2b+q)`. After j return
groups with j less than k they are `(k-j,2j+r)`.

## Construction and current-row observations

The starting head holds q. Digit zero copies the live bit and digit
two inverts it via the [physical sign](../wire/README.md).
The [upper tape](../../../Rule30/DoubleRelayFoldTape.lean) for each pass consists of

```
(0 0 0 0 0) repeated n times
 0 0 0 d 0                     d is 2b
(0 0 0 2 2) repeated k times
```

If k is positive the next pass has n equal to floor(k/2) and b
equal to k mod 2. If k is zero, append two zeros for scan and
judge. This construction never requests the incoming q when
choosing digits. At fixed a the rows for Y equal to 2u and 2u+1
differ at exactly one starting head cell (`paired`).

Let m be the total digit count. The head starts at
`C=29+13*Window.index(13m)+9m` and moves nine sites west each
instruction. An isolated rightmost one moves east at unit speed.
[Live.read](../../../Rule30/DoubleRelayFoldRead.lean) uses m and a bound on
the right support to locate the head and recover both counts and the
exact label from the current row. `Live.unique` proves uniqueness at
fixed m. `trace` identifies the decoded configuration after every
ordinary instruction before or at termination.

The [short controller](../../../Rule30/DoubleRelayFoldLocal.lean) needs only
the head, instruction phase and remaining count clipped to ten.
[Fold.exit](../../../Rule30/DoubleRelayFoldLocal.lean) recovers the label,
zero result for a DEC, and next label. Its bit inputs are the live
bit and up to three high cells. These are the fourth, fifth and
tenth positions counting from the start of the current five-slot
block. Consumed positions use zero. A remaining position j digits
ahead of the current head s uses tick `13j` and site `s-9j-18`.
All the samples are determined by the current 235-cell interval
from `s-216` through `s+18` (`Fold.same`). The clock and head
location use the separate right marker.

## Feedback and interventions

On a pass starting at a head s, let `h=5n+4`. The sign at tick
`13h+11` and site `s-9h-7` becomes Y two ticks later, two sites
west. [Fold.returned](../../../Rule30/DoubleRelayFoldEdit.lean) proves that
after an additional 65k ticks it is also the new low bit in the
next pass whenever k is positive. Reversing just that sign preserves
all the upper sizes. The return has the other Y low bit.
[Fold.propagate](../../../Rule30/DoubleRelayFoldLoop.lean) proves that both
the entering lows and the later written signs remain opposite at
every further pass. `Fold.later` permits the intervention itself at
any later pass and includes the entire earlier column history.

The receiver is the [fixed Flare column](../watch_column/README.md).
A halting run first exhibits two consecutive zeros at site 2 and three
spatial zeros at sites 1 through 3 on
`D=13m+53+26*Window.index(13m)`. A nonhalting run never exhibits
either pattern. The patch starts at site 9 with a period-143 left
exterior and a blank right exterior. [Fold.cost](../../../Rule30/DoubleRelayFoldInput.lean)
bounds m by `20a+25*floor(Y/4)+7`, the patch length by
`(365m+456)/3`, and D by `(715m+939)/3`.

## Replay

```sh
lake build Rule30.DoubleRelayFoldLocal
python3 -m unittest discover -s tests -p test_double_relay_fold.py -v
python3 -m research double_relay_fold 3 9
python3 -m research double_relay_fold 3 9 --edit 1
```

The ordinary row has 10,737 patch sites and 87 instruction slots.
The successive `scan` states immediately after writes have (X,Y)
equal to (5,1), (2,0), (1,0), (0,1). The first pair starts at
21048. Reversing the second sign at tick 713, site 10251 gives
(5,1), (2,1), (1,1), (0,0), and permanent silence. The tests cover
all 21 labels and independently replay complete controller windows
and column histories, including multiple edits. The Lean intervention
theorems concern one edit at any selected pass.
