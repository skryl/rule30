# A mark on a growing queue reaches one stationary clock

**Watch site 0 for three consecutive zeros.** The same fixed test works
at every sender distance. Start the program **(1, 11)** on a single
bit. The target is a one in slot 1. On input 1 the first command
writes a one. The second command reads this generated one, marking
the run. The queue then grows forever. On input 0 the queue empties
before any mark and the receiver keeps time forever.

Place the sender at b = 41n, with n any nonnegative integer. The first
loss occurs at **1442 + 129n** on the positive input. The effect is
also visible as the first pair of lows nine ticks apart at site 0,
the first disagreement at that site with the bit thirteen ticks
earlier, and the first 0010 across sites −3 to 0.

## Four physical launches

Start with the [Canal medium](../overview/README.md) at phase zero
through b. The receiver at 0 will start at phase n modulo 13. Restrict
n to multiples of 13 to fix that phase. Fill b+1 through b+53 with
0x1F5CBA9268729C, lowest site first. The remaining east is blank.
To change the input to zero, turn off the bit at b+49. The two
unmodified inputs run entirely by Rule 30.

| Tick | Slot | Tape on input 1 | Physical sites relative to b | Same sites on input 0 |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | 1 | 49 | 0 |
| 18 | 1 | 1 | 65 | 0 |
| 118 | 0 | 11 | 164, 158 | 11 |
| 254 | 1 | 11 | 294, 292 | 11 |

The last two rows illustrate a possible false reading. Both pairs
on input 0 are high long after its queue empties. Only the positive
input has four real launches. At tick 118, site b+158 holds the
second one. At 254 the same moving ray is now the head at b+294.
The other one at b+292 was appended in the meantime.

The binary strobe is 2, with a literal 111 header at b+51 through
b+53. For every launch k on the positive run, including those after
the break, the tape has floor(k/2)+1 ones. It is marked at every
odd k. The [source invariant](../../../Rule30/WatchHeadCanalAnthemSource.lean)
proves all launch parses and command durations. Only the proof and
the replay follow the moving launch times.

## Which bits mattered?

Keep the six displayed readings as independent diagnostic choices.
The first chooses the initial input. At each of the next three rows,
a separate experiment may set the indicated sites to specified values.
All other cells follow ordinary Rule 30. Exactly one of the 64
assignments yields the alarm. It is the all-high assignment, which
does not change a single cell of the positive orbit. Every other
assignment enters a closed quiet set by tick 1547. This includes
forcing all later readings high after an earlier failure.

The [completeness theorem](../../../Rule30/WatchHeadCanalAnthemEdit.lean)
covers leaving some sites unaltered or choosing their values
adaptively. Any actual change at even one of the five later sites
prevents the alarm.

For n > 0 the clock itself receives one bit of this joint decision.
At tick T = 1421 + 129n the [five receiver cells](../prime_wire/README.md)
at sites 4 through 8 still pass their test on every history.
The unedited positive has 11011. The others have 11110. In both
cases every previous sample at that phase was 11110.
Setting **only site 6** high at T makes all histories silent.
Setting it low forces the break at T + 21 on every history.
[The pin proof](../../../Rule30/WatchHeadCanalAnthemPin.lean) includes the
whole earlier clock trace.

## The later queue can be completely disconnected

At tick 1038 the next positive launch reads 111. From then on every
data tap at every later launch lies strictly east of b+520. The
[distance bound](../../../Rule30/WatchHeadCanalAnthemDistance.lean) includes
even the farthest tap of the growing tape.

In a separate diagnostic let **every cell east of b+520 take any
value independently on every tick from 1038 onward**. The west
continues by the ordinary local rule, including the dependence on the
new neighbor at the cut. The first alarm is still exact for all six
highs. Every rejected history stays silent forever. Thus the later
tape cannot supply an essential part of the decision.

The [isolation proof](../../../Rule30/WatchHeadCanalAnthemTerminal.lean) uses
the finite cone through packet creation at tick 1441 and quiet-set
entry by tick 1547. A packet reproduces itself farther west despite
arbitrary future eastern neighbors. A closed quiet prefix also
remains closed under those neighbors. The [combined theorem](../../../Rule30/WatchHeadCanalAnthemResult.lean)
gives both vertical tests on every such continuation and identifies
their verdict with the source mark on the two ordinary orbits.

This proves separation after **one early mark** on a particular
growing queue. A transmitter for the first mark after an arbitrary
computation remains open. Source exhaustion would give the opposite
answer on these two tapes.

## Reproduce

~~~sh
lake build Rule30.WatchHeadCanalAnthemResult
python -m research watch_head_canal_anthem 1 --all
python -m unittest discover -s tests -p test_watch_head_canal_anthem.py -v
~~~
