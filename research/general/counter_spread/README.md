# Different inputs change every higher counter digit

Give Rule 30 any two different binary messages of the same length.
The two runs use finite patches of the same width between blank
tails. No program length, running time or answer enters the dynamics.
Pick **any higher digit**, as far beyond the original patch as desired.

Once the digits settle, every half-period contains a step at which

1. the two old storage bits agree,
2. the two incoming control bits differ, and
3. the two newly written storage bits differ.

Half a period later this happens again with the **opposite** common
old value. This is about changes in physical writes. Two stored
signals that simply remained opposite would fail the test.

[Arbitrary messages](../../../Rule30/CounterSpreadWord.lean) ·
[One raw input or generated change](../../../Rule30/CounterSpreadDigit.lean) ·
[Replay](counter_spread.py)

## A pair of writes

Run `python3 -m research counter_spread 3 --words 10 01`.
These messages have two digits. Digit 3, numbering from zero,
forms at distance 400 from the advancing western edge in both runs.
At time t its physical site is 400 − t. The three symbols in a
gate are the control, zero neighbor and old storage bit, in that order.

| Input tick | Gate on 10 | Gate on 01 | Common old bit | New on 10 | New on 01 |
| ---: | --- | --- | ---: | ---: | ---: |
| 3,195 | 001 | 101 | 1 | 1 | 0 |
| 3,199 | 100 | 000 | 0 | 1 | 0 |
| 3,203 | 000 | 100 | 0 | 0 | 1 |
| 3,207 | 101 | 001 | 1 | 0 | 1 |

Each result is stored on the next row one site west. The first and
third rows of the table show one repeated comparison, eight ticks apart.

## What is installed?

The [loader](../../../Rule30/CounterSpreadLoad.lean) uses the existing
[finite clock code](../counter/README.md). The chosen message bits are
literal cells. The other cells of the finite code can depend on the
message. The code selects a phase of a finite periodic prefix and
truncates after the last data bit. One extra high gives every message
of the same length a common right endpoint. Both ends of the patch
advance outwards by one site per tick.

Changing the message changes the actual row. If two future rows
matched after a translation, the separation between the two edges
would force equal elapsed times. The edges would then force equal
origins. Closed evolution of the original prefix would recover
equal initial words. [Load.aligned](../../../Rule30/CounterSpreadWord.lean)
rules out such a match. The finite prefix keeps counting. The
higher cells studied here are **initially blank** for every message
when the digit index exceeds the message length.

There is also a [literal two-seed example](../../../Rule30/CounterSpreadLiteral.lean)
that needs no clock encoder. Start with a single one at 0, or put
a second one at 3. From tick 14 the bits eight sites from the
advancing western edge stay opposite. Every digit of index 2 or
higher exhibits the three write properties above. The same
conclusion holds for every higher digit after a single comparison
edit to a settled lower digit on the one-cell run.

## Proof in brief

Write `z(j,t)` for the bit at physical site j − t on tick t.
The update is

    z(j,t+1) = z(j−2,t) XOR (z(j−1,t) OR z(j,t)).

For digit m put p = 2^m. On each run the [clock theorem](../../../Rule30/Clock.lean)
finds the first distance where the settled state fails to repeat
after p ticks. That cell complements after p ticks and its preceding
neighbor stays zero. The two distances j and k **may differ**.
Each digit therefore toggles by its own control two cells west.

The [difference between the digits](../../../Rule30/CounterSpreadCompare.lean)
repeats after p ticks. If the runs never write differently from
equal old bits for p consecutive steps, the difference has no
transition from zero to one in a complete cycle. It must be constant.
Hence the two control streams agree forever from that point.

Equal controls next to the permanent zeros give two matching
columns, aligned by their respective distances. The equation above
determines each column farther west from the two following columns.
[Working backward](../../../Rule30/CounterSpreadIdentity.lean)
forces the two leading ones to align and every preceding cell to
agree. In particular the entire message code agrees. Its periodic
return recovers the initial word, contradicting the choice of two
messages. This works for every start after settlement. The proof
also supplies the very loose uniform starting bound `p × 2^(2p)`.

A separate [three-cell test](../../../Rule30/CounterSpreadResult.lean)
keeps the **same physical coordinates** in both runs. If one earlier
bit remains opposite, even a comparison row with arbitrary eastern
data must produce a fresh difference somewhere in the three cells of
each higher reference gate, in every sufficiently long interval.
The [local identity](../../../Rule30/CounterSpreadGate.lean) and
[interval argument](../../../Rule30/CounterSpread.lean) do not need
a clock on the comparison row.

## What can a fixed station see?

On the same unedited message runs, the [station theorem](../../../Rule30/CounterSpreadStation.lean)
shows any two adjacent fixed sites distinguish the inputs arbitrarily
late. At sites 0 and 1, once the whole code is west of the station,
the two gate histories must differ at least once from tick t through
tick 2t. This is a comparison between runs. It gives no event
exclusive to halts on a single run.

The counter always follows its fixed transition law. The unbounded
response does not supply a program choosing what to write or where
to branch. The changing read coordinates describe the proof, and
are not a stationary alarm.

```sh
python3 -m research counter_spread 2
python3 -m research counter_spread 3 --edit 2
python3 -m research counter_spread 3 --words 10 01
python3 -m unittest tests.python.general.test_counter_spread
lake build Rule30.CounterSpreadStation
```

The short replay checks levels 2 and 3. The first two commands show
the same-coordinate test. The third compares the two actual storage
rays. The program searches for each digit by comparing ordinary
rows p ticks apart, requiring the first difference to remain in
place from the start through the end of a full p-step interval.
