# Stationary detectors for polynomial tests and conditional chains

## A fixed strobe and an answer bit

`Rule30.ClockLatch.polynomial` gives an exact all-time readout for integer
polynomials. With the finite input format of `Polynomial`, each variable
is a list of signs with values +1, −1 and 0. The expression uses constants,
variables, addition, negation and multiplication. On the resulting
ordinary Rule 30 row, watch sites −6 through 1, in increasing order.

| Observed word | Condition |
|---|---|
| 00101010 | The polynomial vanishes. |
| 00101011 | The polynomial is nonzero. |

The selected word first occurs at T and returns every 17 ticks forever.
The other word never occurs. Both detectors share the seven-cell strobe
0010101. Write n for the compiled length of the squared polynomial,
`Polynomial.size w (Polynomial.squared p)`. Then

```
s = floor((54n + 18 + 31) / 32)
T = 384(s+1) + 36 + 21
```

In particular, the time carries no information about the signs once the
variable lengths are fixed. `ClockLatch.same_receiver` shows the entire
initial receiver through the clock and guard agrees for equal lengths.
`ClockLatch.zero` uses the project's `Encoding` with a fixed left period of
816 and a fixed zero right tail. `ClockLatch.counts` specializes the
construction to a binary input and the condition that exactly half the
bits are true. The rails include repeated copies of the sign variables.

The weighted circuit computes the square as a nonnegative timing excess.
Thirty-two additional pad tiles leave 640 sites of extra space for the
clock and guard. The receiver clock samples the physical trit, and the
21-tick linker feeds the result to the stationary latch. The quietness
proof covers every individual tick before entry. It excludes the strobe
on unread packet material and then checks the near end of the clock
and the final two steps separately.

Run these examples in the repository root.

```
python3 -m research polynomial_latch count +-
python3 -m research polynomial_latch count ++
python3 -m research polynomial_latch x x=+
python3 -m research polynomial_latch x x=.
```

The first pair both start reporting at tick 18873, the second pair at
31929. The script builds the part of the initial row in the detector's
causal cone, iterates the raw rule and compares all reports to the
reference answer. The Lean theorems cover arbitrarily many later ticks.

## A receiver for an unknown earlier computation

`Rule30.Runway.handoff` starts with a hypothesis on the row at a single
time h. Put m = 4h+4 for acceptance of true and 4h+5 for acceptance of
false. The hypothesis `Linked` specifies a trit register encoding b at
site 1+110m, m trit swap packets to its left and the programmed left
receiver. The right exterior beyond the register is arbitrary. No
conditions on the earlier rows are needed.

The detector 00101011 first fires at h+216m+21 and repeats at period
17 if the desired bit equals b. Otherwise it stays silent forever.
For times before h a reverse Rule 30 argument is essential. Two
neighboring packets in the correct phase determine a packet in the
previous phase for every choice of the unknown right boundary bits.
One packet of margin per backward step is enough to retain a strip
around the detector. The 12 packet phases exclude the detector there.
After h the swap packets carry the bit left and set its reporting
polarity. This construction uses a receiver whose size depends on h.

## Conditional polynomial chains

`Rule30.BranchAlarm.conditional` applies the receiver to any finite list
of `Branch.Cmd` tests. Each test chooses its polynomial from the previous
physical bit and returns a nonzero flag. The next stage consumes that
result. `BranchAlarm.intermediate` identifies the raw answer site
at each prefix boundary. `BranchAlarm.branches` gives eventual detection
for the whole chain under a fixed-tail `Encoding`. The initial bit
selects the first branch, independently of the program to its left.

The schedule is finite and fixed before launch. The arbitrary waiting
time in the handoff theorem is a parameter of the receiver.
`ClockLatch.reduction` relates a supplied Diophantine representation
to existence of a witness row. Its quantifier ranges over separate
initial rows. Autonomous witness enumeration or stopping of an
unbounded source program on a single row remains open here.
