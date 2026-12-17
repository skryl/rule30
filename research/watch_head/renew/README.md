# Two growing balances that keep changing during comparison

One finite patch on blank backgrounds stores U and V. Every eight
ticks one increases by one and the other keeps its entire value.
**The updated pair supplies the next operation indefinitely.** A
physical comparison of the first updated pair controls a write to
two more records while the increments continue.

For a specified family of initial values the comparison and the
lower write repeat infinitely often on the same orbit. At every
repeat both balances are larger. The initial address selects which
balance to increment first. Later addresses alternate. The comparison
result still needs a route back to this choice for more general control.

## Example

```sh
make orbit_fast
python3 -m research watch_head_renew 1 1
python3 -m research watch_head_renew 1 1 --q 1
python3 -m research watch_head_renew 1 1 --flip control
python3 -m unittest discover -s tests -p test_watch_head_renew.py
```

| Tick | First row | Second row |
| ---: | --- | --- |
| 0 | U=129, V=130 | U=129, V=130 |
| 7 | Choose U | Choose V |
| 8 | U=130, V=130 | U=129, V=131 |
| 9 | Send 1 | Send 0 |
| 16 | U=130, V=131 | U=130, V=131 |
| 24 | U=131, V=131 | U=130, V=132 |
| 2,078 | Equal at launch | Unequal at launch |
| 2,088 | U=260, V=260 | U=259, V=261 |
| 2,089 | Write 11 | Write 00 |

Both examples run autonomously. The third command is a diagnostic
run on the first input. Changing one site at tick 7 exchanges the
two update orders while preserving the lower receiver through the
launch. The comparison then leads to the second result.

## Reading the current pair

The [uninterrupted controller](../../../Rule30/WatchHeadRenew.lean) uses ten
sites ending at the rightmost one. Number them from 0 to 9 in order
of increasing physical coordinate. Interpret the first site as the
least significant bit. On every visit the word is

```text
0x211 + 2X + 4Y + 8Q
```

Eight ticks later the word is eight sites farther right. Q changes
to its complement. Q=0 complements X and keeps Y. Q=1 complements Y
and keeps X. Site 0 is one again. A single further tick at the
corresponding moving site emits NOR of the updated X and Y.
The [forward wall](../../forward/wall/README.md) also uses an eight-tick
alternating controller.

For arbitrary initial amounts U and V, put the extreme ones at

```text
L = −22 − 16V
R =   6 + 16U
```

Use X and Y for their respective parities and choose either Q.
Every interior site below the ten-cell word is free. At a visit
find the current leftmost and rightmost ones L and R. Read X, Y
and Q at R−8, R−7 and R−6. Compute

```text
a = max(0, floor(( R−6)/16))
b = max(0, floor((−L−22)/16))
U = a + ((a mod 2) XOR X)
V = b + ((b mod 2) XOR Y).
```

After two visits both distances have grown by sixteen. At the
intervening visit the changed parity distinguishes the one amount
that has received its next unit. This [decoder](../../../Rule30/WatchHeadRenewDecode.lean)
uses only one row, with any radius covering its support. No
operation count or history is needed.

## Using a changed balance for a choice

For the physical receiver take nonnegative u and d with d ≤ u and set

```text
U = 128u + 1
V = 128d + 2.
```

These are always distinct. After the first increment X=Y=Q, where
Q is the initial address. Even with arbitrary substitutions of the
two new sites X and Y at tick 8, the decoded amounts are

```text
U' = 128u + 2 − X
V' = 128d + 2 + Y
[U'=V'] = [u=d] AND NOR(X,Y).
```

Thus an increment of U creates equality exactly when u=d. An
increment of V never does. With matched lengths and Q=0, flipping
just the written X at tick 8 prevents the equality and exchanges
the next choice. Flipping the other site Y has this effect as well.
These tests use interventions. A general parity substitution need
not preserve the subsequent numeric invariant. The separate tick-7
address substitution preserves the entire update loop.

The compiler prepares a [receiver](../cascade/README.md) in the
free interior by nine inverse steps before starting. Its left packet
at tick 9 ends at −22−2,048d. The outgoing NOR site is 22+2,048u.
Everything strictly between is blank. A tie lets the emitted value
reach site zero just as the left packet reaches it. With d<u the
left packet arrives first. At tick 30+2,048d the first nonzero
window on sites −1, 0, 1 since launch reads 101 for equality and
100 otherwise. One tick later site zero holds the complement of
the choice. Ten ticks after that sites −6, −5 hold

```text
K XOR (NOT choice), choice
```

for an independent input bit K. At this write the upper port is
emitting NOR again. Since the launch pair, both amounts have gained
2+128d. Equality agrees with its value at launch even though it may
have changed during those intervening operations.

## What repeats

Let N = 71+2,048(u+d) and P = 2 × 2^(N−3). At ticks 32nP, for all
natural n, the rightmost N sites return in the frame moving right
one site per tick. The controller and the complete prepared
receiver are present there. The leftmost site has moved left. Both
decoded amounts have gained 2nP. The next increment and the ensuing
comparison and write therefore work for these larger balances at
translated sites. This is a sufficient return interval. No minimal
period is claimed.

The comparison uses a repeated copy of the original length
difference. It does not scan the extra common growth, and the two
amounts cannot be steered independently over many operations.
[The cascade](../cascade/README.md) uses a previous comparison to
choose which of two other amounts to change. Combining that choice
with continued control of these retained amounts remains open.

Import [WatchHeadRenewReturn](../../../Rule30/WatchHeadRenewReturn.lean).
The namespace is `Rule30.HeadRenew`.

| Modules | Main results |
| --- | --- |
| [Port](../../../Rule30/WatchHeadRenew.lean), [Counts](../../../Rule30/WatchHeadRenewCounts.lean) | `Port.advance`, `Port.emit`, `Holds.always`, `Holds.keep` |
| [Decode](../../../Rule30/WatchHeadRenewDecode.lean), [Seed](../../../Rule30/WatchHeadRenewSeed.lean) | `complete`, `unbounded`, `prepared`, `Input.initial`, `Input.armed` |
| [Signal](../../../Rule30/WatchHeadRenewSignal.lean), [Choice](../../../Rule30/WatchHeadRenewChoice.lean) | `Input.Ready.compares`, `Input.Ready.edit`, `Input.switch`, `Input.shield` |
| [Growth](../../../Rule30/WatchHeadRenewGrowth.lean), [Return](../../../Rule30/WatchHeadRenewReturn.lean) | `Input.synchronized`, `Input.late`, `Input.full` |

The [replay](watch_head_renew.py) uses the ordinary Rule 30 runner
to check every intervening update and every tick in the detector
window through the first write. [Tests](../../../tests/python/watch_head/test_watch_head_renew.py)
include independently varied lengths, changed addresses and all
four assignments of the new parity sites. The infinite statements
use induction and light cones in Lean.
