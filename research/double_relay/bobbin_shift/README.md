# Two unbounded registers with a one-bit return

An eight-phase cyclic tag table shifts the low bit of one number into
another, then reads it back to change both future writes. It accepts
independent initial values x,y ≥ 0. The table and initial control bit
are fixed. The queue determines how many commands each pass takes.

## The feedback table

Write X = 1000, Y = 00100000 and M(b) = 0b010000. A high appends
the indicated word. A low appends nothing.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Word | XXX | X | YY | M(0) | ε | X | YY | M(1)Y |

The pass starts at phase 4p with tape X^(x+p) M(b) Y^y. Initially
p = b = 0. A whole pass consumes exactly 4(x+p)+8+8y commands.
Writing q = x mod 2, the next state is

    x' = ceil(3x/2) + b
    y' = 2y + q
    p' = b' = q.

The extra X at p = 1 starts on phase 4 and emits nothing. The other
Xs begin at phase zero, so exactly ceil(x/2) emit XXX. The marker
arrives at phase 4q. Its second bit b appends X when high. Its fourth
bit appends M(q) followed by q copies of Y, and each old Y appends YY.
Subtracting the next alignment p' from the new X count gives x'.
[Feedback](../../../Rule30/DoubleRelayBobbinShiftFeedback.lean) proves the
complete binary queue and program phase at every generation boundary.

## A generated bit controls two later writes

When the new marker reaches the head, its second bit issues X or ε.
After another 9+16y commands, a second sample issues YY or ε.
Here y denotes the count *before* writing the new marker. There
are 2y or 2y+1 copies of Y in the new bank. The second sample reads
the third bit of the extra final record when present, and otherwise
the low third bit of the next pass. It tests the bank's length. The
Y emitted by the marker precedes the old records' children.
[Bank](../../../Rule30/DoubleRelayBobbinShiftBank.lean) proves both decisions.

For x = 5 and y = 3 the first marker is written at command 23.
Its two reads occur at 89 and 146. Flip only the generated head bit
at 89. The following x changes by one. A pass later y changes too,
and after j additional passes the two y values disagree at binary
position j. [Reuse](../../../Rule30/DoubleRelayBobbinShiftReuse.lean) proves
this for every input and every generated marker. It compares generation
boundaries, whose command dates can differ after the intervention.

For positive x the left number grows on every pass. Every finite
string occurs as the q prefix from some positive seed x, independently
of y. No one positive seed has eventually periodic decisions. The
key induction in [Decisions](../../../Rule30/DoubleRelayBobbinShiftDecisions.lean)
starts with equal control bits and an x difference of 2^k d. The
decisions agree for k passes and the x difference becomes 3^k d.
Odd d forces the next decision to differ. The right number retains
the original y above every bit transferred so far.

## Scope and other tables

[Tap](../../../Rule30/DoubleRelayBobbinShiftTap.lean) gives both conditional
writes at real moving [Queue](../../compass_queue/overview/README.md) samples on one
ordinary Rule 30 orbit, with the same encoding for every x,y. The
reader still finds authenticated command openings externally. For
source command t with opening u, let v = u + P·skip(3t,false), where
P is the panel period. The raw bit is read at tick v and laboratory
site v + tap(3t+1). The single-bit intervention above is a source
edit. No stationary detector, physical edit redirecting the entire
orbit, or universal computation follows from this table.

A [general controller](../../../Rule30/DoubleRelayBobbinShift.lean) uses a
one-hot marker, programmable on the old control and the new low bit.
[Run](../../../Rule30/DoubleRelayBobbinShiftRun.lean) gives the exact release
command on every pass and [Edit](../../../Rule30/DoubleRelayBobbinShiftEdit.lean)
inserts a single high before it. [Serial](../../../Rule30/DoubleRelayBobbinShiftSerial.lean)
includes the basic shift (x,y) ↦ (⌊x/2⌋,2y+x mod 2), transfer of
the bits of x+1 with a carry, and a growing stream without feedback.

```sh
lake build Rule30.DoubleRelayBobbinShiftTap
python3 -m research double_relay_bobbin_shift 5 3 --steps 5
python3 -m unittest discover -s tests -p test_double_relay_bobbin_shift.py
```

The replay uses the literal binary tag queue. Lean proves the
connection to moving raw Rule 30 samples.
