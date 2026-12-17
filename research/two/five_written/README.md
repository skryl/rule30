# A just-written digit controls the next subtraction

Two arbitrary-width conditional subtractions exchange threshold tests
on the **new** arithmetic values. Both raw final borrows are always
zero. A nine-tick reader takes the high bit directly from the digit
just written. A one-site intervention on that bit changes the second
write by one unit and can reverse all future returns.

Import `Rule30.TwoFiveWrittenCausal`. Names below are relative to
`Rule30.Two.Feedback.Five.Written`.

## Bias and the physical read

Choose k≥1, B=4^k, operand A and threshold m with 0≤A,m≤B.
Give the [guarded arithmetic command](../five_rearm/README.md) an operand
of k+1 base-four digits. Encode a fixed offset in its initial value.

```
bias = 2B−1−m
X    = A+bias
r    = 1−q
X'   = X−r
A'   = max(0, X'−bias) = max(0, A−r)
```

The actual bit q entering the operation controls r. Since X is
positive, the physical debit always has final borrow zero. The
most significant bit of X' is one exactly when X'≥2B, equivalently
when A'>m. At m=0 a false bit means A'=0. For A=0 and r=1
the physical value lies one below the bias. Saturation is in the
decoding rule. The command does not normalize that case back to the
canonical biased zero.

At the end of the write, with the outgoing borrow at offset 0, the
last digit occupies offsets 6 and 3, low bit first. The first seven
cells there have just eight possible words. Their index is 2d+h
for prior digit d and incoming borrow h at that digit.

```
34, 127, 114, 50, 42, 118, 126, 58
```

Use the 11-bit command 1671 immediately to their left, packed with
the lowest site in the low bit. After nine more ticks, two physical
sites to the left of the old borrow are the just-written bit from
offset 3 and a true right guard. All higher sites were arbitrary.
The reader shields the entire next controller.

* [`terminal` and `sense`](../../../Rule30/TwoFiveWrittenDigit.lean) prove
  the seven-cell packet and read for every terminal digit.
* [`top` and `send`](../../../Rule30/TwoFiveWrittenGate.lean) identify the
  high bit with the actual multi-digit closing value.
* [`Cmd.trace`](../../../Rule30/TwoFiveWrittenTest.lean) proves the comparison,
  the exact physical write, the decoded result and the zero borrow.
* [`intervene`](../../../Rule30/TwoFiveWrittenEdit.lean) proves correct
  reception and protection of all following material when the
  newly written high bit alone is reversed and the borrow is zero.

## Stationary returns

Let A and C have thresholds m and n. On each return, take q from
physical site zero. The two guarded operations and a final inversion
give the following cycle.

```
A'     = max(0, A−(1−q))
p      = [A'>m]
C'     = max(0, C−(1−p))
next q = [C'≤n]
```

[`Loop.all`](../../../Rule30/TwoFiveWrittenLoop.lean) covers all cycles of
one ultimately periodic row. The two countdowns have lengths u,v
and digit widths k+1,l+1. The final westward delay takes
1088+12928(u+v)−8(k+l) ticks. `tuned` extends v if needed.
The period is 13066+142208(u+v). On each return the left program
refreshes the two arithmetic inputs. The new value is actually
read for control. The construction carries just one bit across
periods and still lacks persistent unbounded storage of A' and C'.

### One-cell causal comparison

The first debit finishes P=5973+129280u+8k ticks into a period.
Its raw borrow at physical site J=553+12928u−8k is zero. Change
only site J+3 at that tick. The second operation receives the
complementary command at tick P+9. The two **physical** closing
values of the second operation differ by one for every starting C.
When C>0 the decoded values differ by one as well.

[`Loop.Ready.changed`, `decoded` and `response`](../../../Rule30/TwoFiveWrittenCausal.lean)
cover these claims. If A=m+1 and C=n+1, the ordinary return
alternates. The single intervention, made after any chosen number
of periods, reverses the returning bit at every later return.

## Raw checks

```sh
lake build Rule30.TwoFiveWrittenCausal
python3 -m unittest discover -s tests -p test_two_five_written.py -v
```

Build `orbit_fast` and `preload_fast` for the full suite.
[The Python implementation](two_five_written.py) observes the
arithmetic cells on one Rule 30 cone. The sample at the intervention
tick precedes the change.

```python
from research.two.five_written.two_five_written import Loop, replay

d = Loop.tuned(1, 1)
plain = replay(d, 0, 5)
edited = replay(d, 0, 5, edit=1)
assert [r.outgoing for r in plain] == [1, 0, 1, 0, 1]
assert [r.outgoing for r in edited] == [1, 1, 0, 1, 0]
```

Here the intervention occurs at tick 19047 and site 548.
The tests also use k=67 and l=69 with no padding, sending a
borrow through all digits of both operands in one return.
