# Every head at one site, including two generated digits

At **site −500**, examine the same 18005-sample test on every tick.
It reports **all** the successive queue heads of the
[Fresh cyclic tag family](../port_fresh/README.md), starting with
the very first deletion. The observer receives no configuration,
program, length, starting phase or signal telling it when to look.

[events](../../../Rule30/DoubleRelayDialColumn.lean) proves the equivalence in
both directions for every tick. A report of b completes at time t
exactly when some i has t = 19698i + 19201 and the ordinary cyclic
tag queue at step i has head b. All four choices of the two input
digits share a control tape. There is no external read between steps.

## Source and physical realization

Start with R(a)R(b)D1, where R(c) consists of c and its complement.
The first two rules 1, 0 cause the first pair to append a. The same
two rules cause the second pair to append b. The queue is now D1ab.
Each letter of D is deleted under an empty rule. The sentinel appends
1. The source next uses a and b to admit 0 and 0010 respectively,
then appends a final 1. For ab = 11 this produces 000101. The
program regenerates a pair (b, NOT a) and an older word M with the
same length as D. Each round takes |D| + 14 steps.

[The compiler](../../../Rule30/DoubleRelayDial.lean) produces a four-entry
truth table per instruction. The first four outputs are a, NOT a,
b, NOT b. Next come the older word and 1, then a, b, 1. Finally a
comparison with each of six fixed pairs reports the payload and
its padding. The physical command for a comparison handles all four
possible inputs. It never receives the current pair. The first
round's older bits come from D and all subsequent ones from M.
[The recurrence and source proof](../../../Rule30/DoubleRelayDialRun.lean)
use the same single-deletion transition as the rest of the project.

The [Mealy circuit](../mealy/README.md) uses three passes per
instruction. It exposes both digits on sites −301 and −304 at
tick 19698i + 663, in order except at phase 5 when their order
is reversed. At each crossing of an older bit these two sites
hold the pair at the back of the queue. The column reader uses
neither site. The returned pair is consumed after all older digits
and the sentinel have left. The proof covers arbitrarily many
rounds with no imposed bound on |D|.

## Causal check

Start with a = b = 1. In round 4k, change only site −301 at the
first packet of phase 4 or phase 5, after both singleton writes.
The two times give access to different pending digits at the same
site. [pin and changed](../../../Rule30/DoubleRelayDialSwitch.lean) prove the
physical return and the exact report stream across the intervention.
Keep every report before the selected step. From that step onward
use the queue heads of the ordinary alternative with the selected
digit cleared. Even windows spanning the change are covered.

With D = 1 and M = 0 the first 15 reports give the following.

| Intervention | First six heads | Returned digits | Next head | Six payload and padding heads |
| --- | --- | --- | --- | --- |
| None | 101011 | 11 | 1 | 000101 |
| Tick 79455 | 101011 | 01 | 1 | 001010 |
| Tick 99153 | 101011 | 10 | 1 | 010000 |

The two intervention rows are separate diagnostics. Only the first
row is the original computation. The program is permanently live,
so this result concerns feedback and FIFO order. The physical
register retains two independent digits, and the older words are
supplied by the initial commands. An arbitrarily growing store for
newly generated data is still missing.

```sh
make orbit_fast preload_fast
python3 -m research double_relay_dial 1 0
DIAL_FULL=1 python3 -m unittest tests.python.double_relay.test_double_relay_dial
lake build Rule30.DoubleRelayDialSwitch
```

The [tests](../../../tests/python/double_relay/test_double_relay_dial.py) include a second
physical round switching the older word from 01 to 10, plus all
equal-length word pairs through length three in the instruction
comparison.
