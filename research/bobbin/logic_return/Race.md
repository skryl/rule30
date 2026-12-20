# A race with two live timers and a unary result

The original five-rule source compares two unbounded integers i and j.
While both timers are running, it reduces both by one and adds two
to a third register X. Whichever timer reaches zero first erases the
other timer, including its program. Its own program starts with the
updated register. All of these steps are ordinary cyclic tag commands.

The two initial deadlines are a = 2i and b = 2j + 1. This gives a
definite winner even at i = j. Write k = min(a, b).

| Condition | Winning program | Live register on entry |
|---|---|---|
| i ≤ j | Left | X + 4i |
| i > j | Right | X + 4j + 2 |

Each side holds an arbitrary [unary continuation](../../forward_loom_bobbin/scale/README.md).
The two programs may be completely different. The source uses no
instruction budget. Both timer encodings grow exponentially with the
input numbers and are prepared separately. The timers are consumed.
The result does not establish a reusable universal controller or a
Rule 30 halt detector.

## An example with two different branches

The default left program drains when its register is 0 modulo 5.
The right program drains when its register is 1 modulo 5. Each side
can separately choose any five-bit mask of accepted remainders.
All other results give unbounded growth.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_race --x 1 --i 1 --j 2
python -m research.bobbin.logic_return.bobbin_logic_return_race --x 1 --i 2 --j 1
python -m unittest tests.python.bobbin.test_bobbin_logic_return_race
lake build Rule30.BobbinLogicReturnRaceMask
```

| X | i | j | Program | Value | Binary commands | Outcome |
|---:|---:|---:|---|---:|---:|---|
| 0 | 0 | 0 | Left | 0 | 48,963,754 | No highs |
| 1 | 1 | 2 | Left | 5 | 701,324,302,425,503,254 | No highs |
| 1 | 2 | 1 | Right | 7 | 660,493,017,191,564 | Growing |
| 0 | 2 | 1 | Right | 6 | 660,493,017,191,164 | No highs |

The [replay](bobbin_logic_return_race.py) shares repeated binary strings.
It applies all five standard appendants, then checks the intermediate
program, the register and the verdict. A word with no remaining highs
may still have zeros to drain. The number of commands in the table
includes the 21 sweeps of the [mask test](../../../Rule30/BobbinLogicReturnRaceMask.lean).
That proof establishes exhaustion or unbounded growth for every pair
of masks.

## What cancels a running timer

Use high positions modulo five. A sweep consumes all bits present
at its start. The initial write position is 4.

```text
left timer with a layers    right timer with b layers    1^X 0
```

At each six-sweep boundary while both timers are positive the entire
word has this same form. Each layer delivers the next inner layer
under six entering phases 444444. The rightmost 0 gains two ones
during the same six sweeps. All of these blocks preserve the
entering phases, so the next cycle begins at position 4 again.

Each timer has a different set of five [letter codes](../../../Rule30/BobbinLogicReturnRaceCodes.lean).
The alternative to delivering a letter is to disappear entirely,
without disturbing any other letter's phases. This works even if
arbitrarily many layers remain. The [timer proof](../../../Rule30/BobbinLogicReturnRaceTimer.lean)
composes the five-sweep codes with one elementary inverse sweep.

When a timer reaches zero, its inner program produces the middle
history below. The other timer disappears. The accumulator receives
that same middle history. Its ones each become a 4 and its terminal 0
disappears, giving the phases in the last column.

| Winner | Before both timers | At accumulator | After accumulator |
|---|---|---|---|
| Left | 432430 | 314304 | 324304 |
| Right | 431240 | 302404 | 312404 |

A positive right timer erases on 314304. A positive left timer
erases on 431240. The final column is the first column shifted one
sweep and ending in 4. Thus the queue itself supplies these phases.
[The step proof](../../../Rule30/BobbinLogicReturnRaceStep.lean)
establishes each positive step and both possible exits.

At sweep 6k + 6 the [full binary orbit](../../../Rule30/BobbinLogicReturnRaceRun.lean)
has the same cursor and high residues as the chosen program followed
by X + 2k copies of 4. No inspection, reset or branch choice by a
reader is required during the run.
