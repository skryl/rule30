# Exchange two independent counters by a partial sweep

Each of the two counters has one stored population, and each
population can become the readable one. The [five-appendant
source](../../forward_loom_bobbin/fifo/README.md) first rewrites both.
It then consumes just the leading population and its control. This
puts the second population at the head. The exchange occurs during
the original binary run, with no copying or editing by an observer.

Two facts about termination are now verified in Lean.

* [Bounded CM2](../../../Rule30/BobbinLogicReturnRotateBounded.lean)
  compiles a counter program and depth. The source exhausts exactly
  when the program has halted by that depth. The same controllers
  work on counters of any size.
* [Unbounded CM2](../../../Rule30/BobbinLogicReturnRotateResult.lean)
  has no fuel in its input **if** a finite table of controller words
  satisfies the [return equations](../../../Rule30/BobbinLogicReturnRotateMachine.lean).
  Finding reusable words on this architecture remains open.

These are binary-source results. They do not prove universality of
the source or provide a Rule 30 halt alarm.

## A worked decrement

The [independent replay](bobbin_logic_return_rotate.py) starts with
51,393,748,643 bits represented by shared blocks. It follows both
branch markers and every final high residue. The same five binary
appendants run from beginning to end.

| Event | Active counter | Other counter | Full sweeps |
| --- | ---: | ---: | ---: |
| Initial state | X = 4 | Y = 6 | 0 |
| Pop, then exchange | Y = 6 | X = 3 | 55 |
| Exchange back | X = 3 | Y = 6 | 90 more |

The full and partial sweeps together take 326,275,209,964 ordinary
commands. The two partial sweeps account for 875,756,195 of them.
The replay ends at the two diagnostic markers. They are separate
from the compiler's accepting and permanently live outcomes.

## What changes during the exchange

Let U be the high-residue word `230022`, and let a plain 2 stand
for a single high of residue 2. Write M and T for the two controller
words. The superscripts below indicate repetition counts.

```text
cursor 3     U^(5x+r)   M    2^y   T
                       │           │
              full sweeps, selected by r
                       │           │
cursor 1     2^(ax)    D    U^(by) U^d M'
             └─────────┘
               partial sweep
cursor 3     U^(by+d)  M'   2^(ax+c)   T'
```

For r equal to 1 or 2, the corresponding branch chooses a, b, c and d.
Each multiplier is a product of powers of 2, 3 and 5. Either population
can also be erased. Multiplication is done by the
[transparent arithmetic clocks](Factor.md).

The first part through M emits `2^(ax) D`. Every high of residue 2
at cursor 1 emits another 2 and leaves that cursor unchanged. D is
chosen so that its emission from cursor 1 is `2^c T'` and its exit
cursor is 3. The remaining suffix of the queue stays in front of
these emissions. [Rotate.portion](../../../Rule30/BobbinLogicReturnRotate.lean)
locates the corresponding binary cut even when the tape has zero runs.

## Return equations

The two fields exchange responsibilities. The next T comes from
the current M, and the next M comes from the current T. With X, P,
E the cursor histories after the active register, before the passive
register and at the exit, respectively, the tests in
[Rotate.Works](../../../Rule30/BobbinLogicReturnRotateBoard.lean) are

```text
Sends (X ++ [1]) M (P ++ [3]) (2^c ++ T')
Sends P          T E          (U^d ++ M')
```

Here `Sends` specifies both the outgoing cursor history and the
exact output word. The first test incorporates the extra partial
sweep. There are two such tests per branch, independent of both
counters. For any given successor words, `Rotate.ready` supplies one
pair of controllers for the two branches. Repeatedly applying this
compiler stores each remaining layer in advance. Uniform control
would require the outputs to return to the original finite table.

## Counter instructions

The stored count is `C(0)=1` and `C(n+1)=5 C(n)+2`. The low digit
therefore distinguishes zero from positive counts. In a pop,
quotient extraction on a positive count decrements the counter.
On a zero count the controller restores one copy. A push on the
other register uses `5y+2`. Each live stage ends with the exchange.

| Instruction | First stage | Second stage |
| --- | --- | --- |
| Increment X | Exchange | Push |
| Increment Y | Push | Exchange |
| Test and decrement X | Pop | Exchange |
| Test and decrement Y | Exchange | Pop |
| Halt | Erase both | — |

[The stage proof](../../../Rule30/BobbinLogicReturnRotateCounter.lean)
checks 55 full sweeps for a pop, 90 for a push or simple exchange,
and 94 for erase. The time of the partial sweep depends on the data.
An infinite live execution has strictly increasing binary command
times at nonempty configurations. This rules out earlier exhaustion.

```sh
lake build Rule30.BobbinLogicReturnRotateBounded
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_rotate
python3 -m research.bobbin.logic_return.bobbin_logic_return_rotate --instruction decX --x 4 --y 6
```
