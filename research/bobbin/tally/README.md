# Counting generated heads twice on the original five

On the [Weft](../weft/README.md) installation the moving Rule 30
queue can count arbitrarily many independent bits, combine the
generated signals with a carry and count again. It repeats both
operations every three sweeps on a growing queue. Every input,
intermediate bit and output is a real phase-two command. A high
appends X = `01000`, a low skips. No read is fed back by the observer.

[Tally.physicalAlarm](../../../Rule30/BobbinTallyResult.lean) gives the same
stationary **01 at sites 0 and 1** as before. The independent control
guard selects either the X return and actual exhaustion followed
by the alarm, or this infinite trajectory. [Tally.beyond](../../../Rule30/BobbinTallyResult.lean)
locates both counts at arbitrarily large widths and arbitrarily
late physical ticks, even in excess of the alarm budget.

## What a full addition looks like

Let c be a carry and a,b two operands. At each sufficiently late
round the following three sweeps occur at common source command
numbers for all eight inputs.

| Sweep | Phase-two heads |
|---|---|
| 3r | a, b |
| 3r+1 | c, XOR(a,b), AND(a,b), AND(a,b) |
| 3r+2 | One high at index a+b+c, counting from zero |

The output is one-hot. Its index in binary gives the sum bit and
carry. [Tally.half and Tally.full](../../../Rule30/BobbinTallyResult.lean)
check both identities. The intermediate signals matter on their
own. At the second sweep replacing the four indicated heads by
`1111` produces index 4, which no ordinary three-bit addition
reaches.

## The construction for n operands

Use the [growing trit slots](../trit/README.md). At sweep 3r each
slot consists of r copies of Y = `00100`, one of the three blocks
X, P = `10000`, Z = `00110`, and two further copies of Y. Their
digits are 0, 1, 2. Write d = 1+n(n+1)/2. The [layout](../../../Rule30/BobbinTallyPort.lean)
is as follows.

1. A carry slot with digit c followed by n operand slots with
   digits twice their respective bits.
2. A bank of d copies of digit 1, then two copies of digit 0.
3. The two other cyclic digits for each preceding digit, in order.

The 3(n+d+3) slots have a raw loader of length 45(n+d+3)+4. Each
slot depends on at most one input bit. The last group keeps each
sweep s at the same length 5(s+9)(n+d+3) for every payload.
No population count enters the installer. The observation offsets
below are in five-cell blocks from each sweep start. In every
selected block the fourth cell gives the test, with cell index
5 times the block offset plus 3.

Fix r ≥ d, write L = r+3 and let m be the number of high operands.

* At sweep 3r the n inputs are at offsets iL+r for i from 1 to n.
  Each extra high shifts the next bank one block to the right.
* At sweep 3r+1 read the carry at offset r. In the following
  [test list](../../../Rule30/BobbinTallyVote.lean), put k copies of k
  for k from 1 to n. For entry j of value k, counting entries
  from zero, test offset (n+1+j)L+r+k. Its Z lies at
  (n+1+j)L+r+m, so it reads high exactly when m=k. The surrounding
  Y blocks read low. There are m successful tests. The spare slot
  keeps even the last displaced observation inside the bank.
* At sweep 3r+2 test offsets (n+1+d)L+d+r+i for i from 0 to r.
  The unique high lies at i=m+c. [Tally.physical](../../../Rule30/BobbinTallyPhysical.lean)
  proves all three sets of reads. [Tally.contrast](../../../Rule30/BobbinTallyResult.lean)
  compares two unedited executions with different totals. The
  selected output commands give an exact rightmost discrepancy
  on the raw moving rays. Their absolute physical times can differ.

## Why the second count responds to the first

All d packets contain a Z in the middle sweep. Even a displaced
Z still writes X. The first displacement m persists through two
sweeps, the d packets contribute d new blocks, and the carry
contributes c. Hence the total displacement from the fixed bias
is m+c. It equals the number of high selected sites, which include
the carry. Any independent edits at those sites change the length
by five cells per net high. [Tally.shift](../../../Rule30/BobbinTallyShift.lean)
proves this for arbitrary raw pages. [Tally.result](../../../Rule30/BobbinTallyRelay.lean)
uses it to show that the edited total drives the output.

[Tally.changeable](../../../Rule30/BobbinTallyPhysical.lean) and
[Tally.possible](../../../Rule30/BobbinTallyCause.lean) cover a stronger
test. At any eligible generated sweep replace just the n operand
cells by any other n bits. Both later banks compute the appropriate
answers, including the unchanged carry. One may then replace
just the d intermediate cells by any d bits, even after the first
replacement. Every source continuation from each edited page gives
the corresponding reports. The second edit leaves the start of the
third sweep fixed. The first edit can change it.

These edits are logical source tests. No implementation as a fixed
set of Rule 30 cell flips is assumed. In an unedited execution the
same values recur at the selected rounds. The
[four-block classification](../trit/README.md) still applies. This
gives two levels of causal arithmetic, with no instruction-dependent
exit or unbounded number of independent markers.

## Replay

```sh
lake build Rule30.BobbinTallyResult
python3 -m unittest discover -s tests -p test_bobbin_tally.py
python3 -m research bobbin_tally 101
python3 -m research bobbin_tally 101 --replace 11
python3 -m research bobbin_tally 101 --replace 11 --relay 1111
python3 -m research bobbin_tally 101 --control 01
```

The first bit is the carry. The replay executes the raw source
from the generated precursor and checks the Duet outlet separately.
Lean handles the full installation. For the default XOR guard the
accepting branch first empties at command 24618 from that precursor.
The three rejecting examples give the following trace at r=4.

| Input heads | Generated | After second edit | Third sweep starts | Output |
|---|---|---|---:|---|
| 01 | 1100 | 1100 | 30684 | 00100 |
| 11 | 1011 | 1011 | 30689 | 00010 |
| 11 | 1011 | 1111 | 30689 | 00001 |
