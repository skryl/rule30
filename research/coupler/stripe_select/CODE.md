# Read all earlier writes at a later decision

A second layout of the [addressed toggle](README.md) restores
the **changed records** at later handoffs. The initial address
can still be set after the entire tape is prepared. Both
destinations at every stage contain independently chosen data.

The shorter variant gives one operation every 64 ticks using
128 initial cells per operation and a two-cell starting address.
Both layouts use blank exteriors and the same receiver.

## Choose the schedule

For each stage choose any positive multiple D of 64. The
receiver is 2D moving sites west of the current command. At its
first high on site 11 of the block, five ticks remain until the
next address and both changed or retained records are available.

* **Short program.** Set every D to 64. Each block is present
  literally at the start of its own operation. More distant
  blocks remain encoded. Earlier results can evolve away.
* **Readable history.** Let t be the sum of all earlier delays.
  Choose D = 64 × 2^(2t+2). At every boundary all earlier
  seven-cell outputs return at their original moving sites,
  simultaneously. This includes both copies of each changed
  record, each untouched record and every address sent onward.

For the second statement, the eastern region through the
present command is 2t+2 cells wide. Beyond it the row stays
blank. Each additional site can at most double a return time.
Therefore 2^(2t+2) ticks restore the whole region to its state
at the current boundary. Every later delay is divisible by the
same number. This argument applies to each earlier output.

## Prepare only the passive tape

Working backwards from an empty program, suppose the remaining
tape is w bits long. At its eastern end append the eleven literal
bits for the current receiver and zeros beyond. Invert D updates
through the first w+11 sites in the east-moving frame. For each
step solve from east to west using

```text
earlier[j] = later[j] XOR (earlier[j+1] OR earlier[j+2]).
```

The top eleven sites return after 64 ticks with blanks to their
east. They are already correct before the operation. Pad with
zeros to width w+2D. Repeat until the program is complete, then
append b and 1. This construction does not evaluate the future
address sequence.

During execution the incoming command affects the active block.
At exactly D ticks it still cannot have influenced any cell
strictly west of that block. Thus the entire lower tape is
restored to the prescribed encoding of the remaining program.
Induction covers any finite sequence of delays, operands and
choices of forwarding the old or new value.

## Verification

The main theorems in `Rule30.WriteChain.Select.Code` are
[restore](../../../Rule30/CouplerStripeSelectCodeInverse.lean),
[prepared](../../../Rule30/CouplerStripeSelectCodePad.lean),
[Has.step](../../../Rule30/CouplerStripeSelectCodeTape.lean),
[handoff and compact](../../../Rule30/CouplerStripeSelectCodeRun.lean)
and [saved](../../../Rule30/CouplerStripeSelectCodeHistory.lean).

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_code --address 0
python3 -m research.coupler.stripe_select.coupler_stripe_select_code --address 1
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_code
lake build Rule30.CouplerStripeSelectCodeHistory
```

The general readable-history bound grows very quickly. For
a small [forward replay](coupler_stripe_select_code.py) use
delays 64 and 19,264, with records 10 and 11 and both stages
forwarding the new value. At tick 19,328 the first output
at moving sites 38,528 through 38,534 is the same as at tick 64.
The second output is at moving sites 0 through 6.

| Initial address | Earlier output | New output |
|---:|---|---|
| 0 | `1111011` | `0100011` |
| 1 | `0100000` | `0111000` |

These two short returns are finite replay observations. The
general Lean history proof uses the longer spacing above.

The accessible output history is read at specified boundaries.
A physical path to request an earlier pair for another operation
has yet to be established. Both schedules use a finite program.
