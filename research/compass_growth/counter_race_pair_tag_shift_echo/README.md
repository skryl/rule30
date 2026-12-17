# A generated tag letter chooses a second appendant

[Payload](../counter_race_pair_tag_shift_payload/README.md)
carried each arbitrary input bit to a sterile phase. Here the first
generated letter chooses between two different productive phases.
That second write carries the value onward to another queue read.
All three observations lie on one rightgoing Rule 30 characteristic.

The finite receiver samples four stationary sites. Site 8 supplies
the clock and a fixed halt detector. The other three positions
depend on the size of the input. A single encoder accepts ordinary
input tapes of the stated form. Its two exterior periods are fixed.

## The two writes

Use letters `A = 100000`, `P = 001000`, `V = 100010`,
`C₀ = 000010`, `C₁ = 000001`. Define `U₀ = A`, `U₁ = P`,
`V₀ = A` and `V₁ = V`. The cyclic table starts at phase 0.

| Phase | Appendant |
| --- | --- |
| 0, 1, 7, 8, 9 | A |
| 2, 3 | V |
| 4 | AP |
| 5 | PP |
| 6, 10, 11 | empty |

Take `r = m+1` payload bits and `c ≥ r+1`. The original tape is

```
(Cᵥ₀ A) … (Cᵥₘ A) (A P)^(c−r−1) A A
```

An optional final zero marks the infinite branch. Write `s = 1`
when marked and `s = 0` otherwise. At command `12c` the original
pairs have all been popped. The tape holds the optional zero and
`2c−1` generated letters. Its first r pairs are `Uᵥ P`.

For bit `x = vⱼ`, the ordinary commands are as follows.

| Command, starting at zero | Action |
| --- | --- |
| `12j+4+x` | The one in Cₓ writes Uₓ P. |
| `12(c+j)+2x+s` | The one generated in Uₓ writes Vₓ. |
| `6(4c−1+2j)+4+s` | The variable fifth bit generated in Vₓ is popped. |

Both choices at the second step are productive. The final variable
item reaches phase 10 or 11, where it is sterile. The first `2r`
generated groups all replace a letter. After that, even groups
replace one and odd groups do so only on the marked branch.
The unmarked queue first empties after `12(3c+m)` commands.
The marked queue remains live with its shift intact forever.

`written`, `rewritten` and `returned` identify the commands directly
using ordinary cyclic-tag semantics. `ordinary` covers all six heads
of every group and `halts` proves both outcomes.

## Physical observations

Choose `n` satisfying `b = 13(n+1)−2 = 2c+m`. The same old
[site-8 clock](../counter_race_pair_tag_shift_column_nine/README.md)
is prepared through update `92+22(c+m)`. The duration of a group
is eleven ticks. For `T = 22(3c+m)`, the temporal word `10100101`
first ends at `T+8` on the finite branch. Four consecutive ones
first end at `T+11`. Neither alarm occurs on the infinite branch.

Set `D = 22c`, `L = 22m+3`, `X = 44b+256+L`,
`Y = X+D`, `Z = X+2D`. Only the L-site strip ending at X depends
on the message values. Every cell east of X starts blank.
On an unedited orbit the same raw bit is read at

```
(X, 22j+1), (Y, D+22j+1), (Z, 2D+22j+1)
```

The carrier is the same triangular right edge as in Payload. All
three gates and latches work for every width when D is a multiple
of `2^L`. For instance take

```
c = (6m+12) · 4096^ceil(L/12)
n = (2c+m+2)/13 − 1
```

The zero-filler encoder `Parse.install` parses the ordinary tape.
`Parse.every_message` proves the three readings, all ordinary
commands and the fixed alarm at this sufficient size.
`Parse.same_shape` proves that the patch bounds agree for all
messages and both branches at a fixed geometry.

## Receiver

The four columns are scanned every tick. The latest thirteen samples
and six persistent bits suffice. Three latches close their respective
columns after their last packets. The other three bits track group
parity and the preceding two packet gates. The clock supplies each
group start and the orientation.

The last return arrives eleven ticks after the start of its group
because the intermediate queue has `2c−1` letters. The receiver can
see the next gate and value by the thirteenth sample. At tick
`11g+12` it reports the six heads of group g. It selects, in order,

1. Vₓ from a packet in Z's next group,
2. Uₓ from a packet in Y's current group,
3. Cₓ from a packet in X's current group,
4. P or A according to the neighboring gates, parity and latches.

On the marked branch the last zero from the preceding letter becomes
the first bit of a shifted group. The table selects a word from the
observed bit. No external device writes any bit back to the row.
`all_ticks` excludes off-clock reports and `commands` identifies each
reported word. The separate site-8 alarm needs no data columns.

## Causal checks

At tick `22j+1+d` flip the cell at `X+d` once. The diagnostic uses
the actual edited rows as the input to the same receiver. The theorem
`Cut.chain` determines the three corresponding words for every d.

| Edit distance | C choice | U choice | V choice |
| --- | --- | --- | --- |
| 0 | reversed | reversed | reversed |
| 1 through D | original | reversed | reversed |
| D+1 through 2D | original | original | reversed |

For example, `10101` at n = 1 has stations 8, 1403, 1623 and 1843.
D is 220. On the unmarked run, the reports for j = 2 occur at
ticks 56, 276 and 485. These are the observed words.

| Intervention | First | Second | Third |
| --- | --- | --- | --- |
| None | 000001 | 001000 | 100010 |
| Site 1513 at tick 155 | 000001 | 100000 | 100000 |
| Site 1733 at tick 375 | 000001 | 001000 | 100000 |

The unedited finite run executes 408 commands. The two alarms end at
ticks 756 and 759. The same intervention laws hold on the infinite
branch. The claim concerns these three corresponding reports.
Subsequent gates or other reports may also change after an edit.

## Replay and limits

The small Python installations use a weaker condition checked on
the exact finite right edge. A bit-parallel search assigns unused
samples between packets. Each candidate must work at both delays
and for both possibilities for the upcoming bit. The finite search
can fail on a chosen prefix and size. The unbounded Lean proof uses
the sufficient period above. The test suite checks both outcomes of
every nonempty message through length five and compares individual
commands to the ordinary source, including a twelve-bit example.

This family has two successive productive selections. The same
physical bit continues east through both of them. The mapping from
that bit to a six-command word belongs to the passive receiver.
The extra zero still decides exhaustion independently of the data.
Neither a new nonlinear bit generated by the second selection nor
unbounded productive feedback has been proved here.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftEchoCode
python3 -m research compass_growth_counter_race_pair_tag_shift_echo 10101 --interrupt 2
python3 -m research compass_growth_counter_race_pair_tag_shift_echo 10101 --interrupt 2 --marked
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_echo.py'
```
