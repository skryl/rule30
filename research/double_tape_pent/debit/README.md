# Carry from a data write to the next remote command

One unedited Rule 30 orbit tests an arbitrarily wide X, writes a pending
command for Y, applies it to an arbitrarily wide Y and reports underflow
at a fixed detector. Both input words are supplied once, low bits first.
The tape compiler needs no test results or predicted borrow values.

## Physical path

The returning phase exposes a bit $q$ and a high guard at sites −2 and
−1. A pending bit $d$ waits at −4−2k, separated by 2k+1 zeros. At tick
$k+1$, site −3−k holds $d$ XOR $q$. A zero there enables debit. That
actual cell completes the first of five 19-bit packet commands in
[the rewrite pass](../../../Rule30/DoubleTapePentRewritePass.lean). It selects
packet 2 on zero or packet 3 on one. Every operand digit $a$ then
uses the same five commands

```
136047  485865  (81290 + 262144*a)  140453  140453
```

These are the high gates from [four debits](../arithmetic/README.md).
The restricted packet action makes register maps unnecessary.

| Packet | Write on $a$ | Exit on 0 | Exit on 1 |
|---|---|---|---|
| 2 | !a | 4 | 3 |
| 4 | !a | 2 | 3 |
| 3 | a | 3 | 3 |

Digit $i$ starts at $t=k+66+65i$, site $x=-32-k-30i$. Its sole literal
is sampled at $(t+26,x-13)$. The last of four consecutive writes is at
$(t+32,x-7)$, active high. For an even block width $n$, underflow
returns packet 2, hence station phase 0. All other executions return
packet 3, phase 1. This takes $3209+11k+365n$ ticks. A pending zero
on each continuation applies the outstanding borrow to the next block.

X starts with $q=d=0$. A pending one on the first Y block enables its
debit precisely on positive X. A pending zero instead selects X=0.
Words wrap modulo their respective powers of two. The terminal report
fires exactly once, 6566 ticks after all blocks, iff Y was enabled and
zero. For that fixed all-tick detector each gap is at least 142 and
each block period at most 9292. The arithmetic itself needs neither
bound. A 12-bit block at gap 142 takes 9151 ticks. A two-bit block uses
5501 ticks there and allows gaps through 486.

## A data intervention

Suppose X=0. Select any two-bit block of X at gap $k$, even with
arbitrarily many other blocks before and after. Its updated high digit
is a physical one at tick $k+163$, site −69−k, relative to the block
start. Flip just this cell. Ordinary evolution from the modified row
returns a nonzero phase at the same deadline, with the entire lower
continuation unchanged. Subsequent X blocks stop borrowing. The
distant Y command reverses, the Y literals remain intact, and the
alarm criterion reverses when Y=0. Any of the three preceding writes
on the same ray also works.

For two X pairs at gaps 142 and 151, Y=0 at gap 142 and positive
polarity, the ordinary run has no hits. Flipping the first pair's
high output at $(305,-211)$ changes the second X command, changes
the Y command at $(11244,-145)$, makes the updated Y word 3 and
produces the unique hit at tick 23168. The tests also intervene
directly on the Y command and exhaust all four write positions
in both X blocks.

## Verification

```sh
lake build Rule30.DoubleTapePentDebitCausal
python3 -m research double_tape_pent_debit
python3 -m unittest discover -s tests -p 'test_double_tape_pent_debit.py'
```

The physical replay tests use the repository's orbit_fast and
preload_fast executables. Python samples finite light cones. Lean
proves the all-time statements and finite patch with fixed stock west
and blank east.

* [Carry](../../../Rule30/TwoFiveFourthCarry.lean) proves the raw packet action,
  the measured input and output digits and the integer balance.
* In `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit`,
  [Bank.wire](../../../Rule30/DoubleTapePentDebitBank.lean) characterizes each
  actual written command by the preceding low digits.
  [Job.live, Job.effect, Job.pulse and Job.physical](../../../Rule30/DoubleTapePentDebitJob.lean)
  connect both registers to the terminal report and finite encoding.
* [Cut.last, Cut.causal and Cut.pulse](../../../Rule30/DoubleTapePentDebitCausal.lean)
  give the physical data intervention, subsequent changed command,
  updated Y and exact arrival time.

The next command is genuinely written by the running computation.
The operands are fresh. This construction passes a borrow between
blocks and does not yet feed a complete updated word back to its own
input for an unbounded loop.
