# A common schedule of repeated halt reports

[Twin](../../../Rule30/PentaTwin.lean) implements arbitrary two-counter programs
with a single designated report symbol. Every controller cycle doubles
the word and rotates half of it. Every instruction takes two cycles,
including a halt. At halt the controller stays live and regenerates the
report indefinitely. Any number of missed reports is harmless.

[The symbolic theorem](../../../Rule30/PentaTwinAll.lean) covers every cycle.
At the binary level, [the schedule](../../../Rule30/PentaTwinSchedule.lean) takes
a [calibrated translation](../../../Rule30/PentaTempoShape.lean) as a parameter.
With that translation, the same fixed list of binary command indices
serves **all initial tape lengths**. The raw tape stays nonempty.
A high head bit at one of those indices is the entire report.

This distinction matters. Many other binary heads are high during
ordinary execution. The schedule selects specific commands. It makes
no claim about observing every Rule 30 tick, fixed spatial sites, or
an intrinsic oscillator.

## Where the bit comes from

The [two-register representation](../counter/README.md) has a forward and
a reverse wing per counter. Twin nests them around a shared center,
with one edge marker per wing.

```
X forward | X edge | Y forward | Y edge | rim | rim | Y edge | Y reverse | X edge | X reverse
```

A decrement starts at bit 0. The active forward wing delivers 1 exactly
on zero. Its edge uses that bit to restore the zero representation.
The other register passes the bit through. The left rim records the bit
in a final answer letter. The mirror wings return the bit to 0. An
increment uses the same layout and leaves the bit at 0. At a halt,
all program labels use a common reserved code, and the answer is the
single designated symbol `Twin.alarm`.

The first scan rotates through the left rim. The answer is now last.
The next scan broadcasts its bit to choose the correct next label
throughout the word. After rotating the other half, the rims return to
the middle. A [two-letter packet](../../../Rule30/PentaTwinPack.lean) holds the
tail of any three-letter substitution. Blank cells fill unused places.
Every cell emits exactly two successors in both scans. Erasing blanks
and unpacking the packets gives exactly the original counter operation.

For any initial half width H ≥ 2ˣ + 2ʸ + 3, the word after k cycles has
length 2^k · 2H. [Twin.every](../../../Rule30/PentaTwinAll.lean)
proves the alarm is absent before the last position. It is present there
exactly when k = 2n+1 and the source is halted after n steps. The
alphabet has 57 symbols per label including the extra halt code.
The table is fixed before the initial values are supplied.

## From capacities to a single calendar

A timing certificate supplies a frame width F and a charge A. At
width H, the encoded input contains 10FH bits. The ordinary scan costs
AH appended bits and the broadcast costs twice that amount. The new
width is 4H. The certificate places the report seven commands before
the end of the ordinary scan's output. Consequently
[Twin.sample](../../../Rule30/PentaTwinDate.lean) reads the head at

```
D(H,n) = 10FH + AH(2·4ⁿ − 1) − 7
```

and obtains exactly the stopped predicate after n instructions.
Those dates still depend on the initial capacity.

Assume A ≥ 20F. Choose m = x + y + 1 and H = 16ᵐ. This capacity always
fits. Prepend (A − 10F)(H − 1) zeros to the encoded input. Since H is
1 modulo 5, the [delay](../../../Rule30/PentaTwinDelay.lean) is a multiple of
five. All subsequent commands and phases are unchanged. The
[alignment identity](../../../Rule30/PentaTwinCalendar.lean) is

```
D(1,2m+n) = (A − 10F)(H − 1) + D(H,n).
```

All preceding dates D(1,j) for j < 2m fall inside the initial zeros.
Thus an observer can ignore the capacity and use D(1,j) for all j.
The dates start at 10F + A − 7 and advance by multiplying by four
and adding 3(A − 10F + 7). The observer needs neither the tape length
nor the time of a successful test.

[Universal.terminates](../../../Rule30/PentaTwinUniversal.lean) takes a wide
timing certificate for the [fixed interpreter](../../../Rule30/DoubleRelayBobbinUniversal.lean).
Both the table and the command schedule are then independent of the
CM2 program and initial configuration. `Universal.permanent` proves
that every sufficiently late scheduled head is high exactly on
termination. `Universal.cofinal` allows dropping any set of samples
as long as some arbitrarily late samples remain.

## Replay

```sh
python -m research penta_twin 3 0 --capacity 12 --reports 12
python -m unittest discover -s tests -p 'test_penta_twin.py'
```

The transfer loop starts with X = 3, Y = 0 and first reports at
instruction 7. Every later report is high. Starting instead at
X = 0, Y = 3 with the same capacity moves the first report to
instruction 1. Both have exactly 48 · 4ⁿ symbols at report n.

The Python replay runs the symbolic table, counting long runs of blanks.
It checks each instruction against an independent interpreter. Tests
also compare against uncompressed scans, cover a nonhalting loop, and
check the calendar equations. They do not materialize a large binary
directory or simulate a Rule 30 orbit.
