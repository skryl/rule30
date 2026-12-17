# A self-checking base-six history on one Rule 30 row

[Theorem `single_row`](../../../Rule30/TwoSixLogSupport.lean) covers **every
finite two-counter table, every input and arbitrarily many steps**.
There is one binary encoder on blank tails and one Boolean function
`observe : List Bool → Bool`. At any time give the function the current
word from the rightmost through the leftmost one, including both.
It receives no program, input, elapsed time or previous observations.

A program halts exactly when some physical tick passes this check.
Thus an observer may sample every tick, with no instruction schedule.
On nonhalting inputs every tick is rejected.

**This remains an external computation.** The support grows by two
cells per tick. The function can scan that entire word, recover moving
ray addresses, check a history of unbounded length and replay a candidate
root. A fixed stationary detector for universal programs remains open.

## How each instruction gets written

The base-six machine stores N = 2^X·3^Y, with low digit first.
Multiplication by two or three and exact division by those factors
implement the [four arithmetic operations](../../two/quotient/README.md). A failed
division keeps N and takes the zero branch. The old label and the
low digit select a common mode and the next label. For neighbors
a, b, c from low to high, the next middle digit is

| Mode | New digit |
| --- | --- |
| Hold | b |
| Twice | 2(b mod 3) + floor(a/3) |
| Triple | 3(b mod 2) + floor(a/2) |
| Half | floor(b/2) + 3(c mod 2) |
| Third | floor(b/3) + 2(c mod 3) |

Missing digits are zero. One extra high digit is emitted per step,
even when zero. This is the finite sweep from
[TwoSixStream](../../../Rule30/TwoSixStream.lean).

The initial row contains the [short stored-program
encoding](../../two_ray/short/README.md) of the instruction table and only the
first record. After the raw table, each letter occupies three dyadic
rays, low bit first. Letters 0 through 5 are digits. A run of q+1
sixes starts a record at program label q. A seven ends the entire
log. Each record has at least one digit.

[The writer](../../../Rule30/TwoSixLogWrite.lean) appends one letter at the
first seven. Suppose its first ray is i. The target is a new letter
followed by a seven, a total of six bits. Test the six sites in order.
At offset j, wait 2^(i+j) physical ticks if the bit differs from its
target. This toggles that bit and preserves every earlier ray. The
resulting delay is a positive multiple of 2^i, at most 63·2^i.
`earliest` proves it is the first successful multiple. At every
completed append the old data and all old program bits still agree.

[The streaming pass](../../../Rule30/TwoSixLogStream.lean) writes the new
label run, then processes the old digits in order. It keeps the
previous digit and mode, and reads the next two digits directly
from the updated physical board. The observation algorithm also
needs addresses and the current record length. `Ready.sent` proves
the pass appends exactly the specified successor. The old log is
preserved and a fresh final seven restores the interface.

For a log of L letters after a header of h rays the frontier is at
i = h+3L. An instruction emitting k letters takes at least k ticks
and at most 9(2^(i+3k) − 2^i) ticks. The physical clock is
unbounded. [`record_at`](../../../Rule30/TwoSixLogProgram.lean) recovers the
program and encoded registers at every checkpoint.
[`orbit`](../../../Rule30/TwoSixLogClock.lean) proves that the successive
observations are strictly later rows of a single unmodified orbit,
each containing the whole history so far.

## Why a forged log does not count

A seven, a halt label or a plausible run of records can appear at
the wrong time. The checker performs two independent validations.

1. [`audit`](../../../Rule30/TwoSixLogCheck.lean) parses the final record,
   removes it and checks that its predecessor implies it. The
   recursion ends at the initial record. The finite sweep checks
   every neighboring pair. [`Certificate.sound`](../../../Rule30/TwoSixLogAudit.lean)
   proves that all accepted records are the actual source history
   from the proposed first record. A program and input supplied
   separately would suffice for the weaker theorem `all_ticks`.
2. [`checkRoot`](../../../Rule30/TwoSixLogObserve.lean) constructs the
   candidate installation from the table and first record in this
   row. The width difference determines the only possible age.
   It evolves that candidate to this age and compares the entire
   finite support. The isolated initial edge of the short encoder
   cannot recur. [Orbit separation](../../../Rule30/TwoRaySeparate.lean)
   proves that agreement forces the correct installation, even
   when no visit date is known.

The final record must also be at a halt instruction. This yields
[`verified`](../../../Rule30/TwoSixLogVerify.lean), followed by the executable
Boolean check and the exact support-only theorem. The proof does
not require efficiency of root reconstruction. A verifier based on
an unrestricted history can in principle be powered by any process
that enumerates enough finite words. Its existence alone does not
prove Rule 30 universality.

## Replay

```sh
lake build Rule30.TwoSixLogSupport
python3 -m unittest tests.python.two_six.test_two_six_log
python3 -m research two_six_log --operation incX
python3 -m research two_six_log --operation decX --bare
```

The default executable uses the stored table. The optional
`--bare` format omits the header and gives the program separately
to demonstrate more operations with smaller columns. The default
24-ray cap limits exponential memory use. It raises `LimitError`
when exceeded. The Lean theorem has no cap.

| Input from label zero | Format | First step tick |
| --- | --- | ---: |
| INC X back to zero, X=Y=0 | Stored | 3056640 |
| INC Y back to zero, X=Y=0 | Stored | 658432 |
| DEC X, halt on zero, X=Y=0 | Bare | 912832 |
| DEC X, halt on zero, X=1 and Y=0 | Bare | 7885312 |
| DEC Y, halt on zero, X=0 and Y=1 | Bare | 6137344 |

Tests compare the Lean input patches, each of the five modes,
earliest aligned writes by independent single-tick updates and
both label branches. They also change the spare western cell
while leaving the entire readable history intact. Root validation
rejects the edited word.
