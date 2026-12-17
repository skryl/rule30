# One observed site and a receiver with a growing register

[Bank.fixedDirect and Bank.twinDirect](../../../Rule30/TrackQuorumBankResult.lean)
read the same physical site at every tick on the unshifted eight-rule
[Fixed](../../../Rule30/DoubleRelayBobbinTrackFixed.lean) and
[Twin.Fixed](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean) encodings.
For either table the observation is

```
f(t) = run x t 0
```

The Boolean [Bank.detect](../../../Rule30/TrackQuorumBankDirect.lean) takes a
finite list of these bits, including tick zero. A prefix is accepted
if and only if its last tick is the receiver's terminal report.
A report exists exactly when the source CM2 machine terminates.
[Bank.terminal](../../../Rule30/TrackQuorumBankResult.lean) proves that the
report is unique and coincides with a genuine Queue opening on the
unedited orbit with empty tape.

**The receiver does substantial external work.** It updates a copy
of the eastern half-line, reconstructs a growing diagonal of the
past and counts down between openings. Startup can use an auxiliary
Rule 30 orbit with a fixed, finite seed. The observed input itself
is a single Rule 30 orbit. There is no bounded-state or autonomous
local halt claim. The direct test has no tap lookup, polarity table,
input-length argument, candidate tape enumeration or source simulator.

## Supplying the second bit

The [stationary diagonal meter](../../../Rule30/TrackLyricWestProbe.lean)
ordinarily reads sites 0 and 1. The second can be supplied before
the current reading at site 0. At tick zero all Queue words share
the same eastern half-line. On later rows site zero is its only
new boundary value.

Let H be the table header bits and pack them with the western bit
least significant. Define F(u) by the following integer operation.

```
F(u) = u XOR ((u >> 1) OR (u >> 2))
E(0) = F(pack(H ++ [1]))
E(t+1) = F((E(t) << 1) OR f(t))
```

[Bank.pair](../../../Rule30/TrackQuorumBankPoint.lean) proves that bit zero
of E(t) is exactly site 1. The whole register contains sites 1, 2,
3 and so on, with zeros above bit |H|+t. The [general register](../../../Rule30/TrackQuorumBankTrace.lean)
also works for any nondecreasing sequence of nonnegative sites.
After each step, right-shift the register by the displacement. On
the physical input, a site s(t) needs at most
max(0, |H| + 1 + t − s(t)) bits in this register.

From the pair, a diagonal sweep recovers for each 0 ≤ d ≤ t
the two adjacent cells at positions −d and 1−d on row t−d. In
the [live receiver](../../../Rule30/TrackQuorumBankLive.lean) each new
raw bit and the current device state suffice for the next update.
After startup the device takes no absolute time argument.

## Learning the length without calibration

Write P for the fixed panel period and N for the unknown number
of Queue letters. A word w is represented by the octal number B(w)
with a low digit 4 for false or 6 for true, then the digits of its
tail. Its panel phase is L = B(w)+1. The westernmost occupied
site at time zero is −m, where m = 2(PL+1).

The [pilot](../../../Rule30/TrackQuorumBankPilot.lean) tests k = 0, 1, 2, …
at times T = 8P·8^k. The following steps use only the receiver and
the fixed header.

1. Let d be the largest address of a nonblank pair on the diagonal.
   Estimate n = floor(max(0, d − T/2 − 1) / P). Reject this trial if
   n > 8^k.
2. Freeze the portion of row T beginning at zero, already available
   as the integer (E(T) shifted left by one) OR f(T).
3. Compare that integer against the [auxiliary header orbit](../../../Rule30/TrackQuorumBankMaster.lean)
   at date r = T + Pn + 1, beginning at position Pn + 1. Its seed
   is the fixed word 1 H 1 at zero with blank exteriors. Its entire
   evolution is independent of the readings. For a permitted n the
   comparison has T < r ≤ 2T. It finishes before the next trial and
   before the first live visit for length k.

The first successful index is exactly N. If N ≤ k, the initial
western edge is in range. The meter gives d = (T+m)/2 and hence
n = L. The comparison is then an equality of two observations of
the same header orbit at the same age.

If N > k, the first k+1 octal digits of L give a residue strictly
above 8^k modulo 8^(k+1). Every permitted estimate n differs in
some binary place i ≤ 3k+2. The [first differing characteristic](../../../Rule30/TrackQuorumBankSeparate.lean)
reaches the measured eastern register by T. That proof uses the
mathematical position of a tap. Neither the calculation of n nor
the comparison needs to find one.

[BankReplay](../../../Rule30/TrackQuorumBankReplay.lean) gives an equivalent
implementation using a finite clipped integer and at most 2T local
steps per trial. The live phase can discard the reference orbit and
the frozen copy after a successful comparison.

## Time, memory and the newly arrived bit

For the two universal compilers the first production is productive
and has B-value C = 39268272548. The first live visit is at
P·(1 + C·8^N), the first generated opening. Later visits use the
[diagonal meter and countdown](../../../Rule30/TrackLyricWestProbeTick.lean).
If the initial patch extends m sites west, the diagonal's final
retained address during live operation is floor((t+m+1)/2). Thus
the extra stationary channel and the diagonal require linearly
growing storage in physical ticks. Performing each sweep also takes
growing work. These costs do not bound the source running time.
The initial patch and startup dates for the universal instances
are themselves enormous.

At an opening, the previous diagonal's last address must now carry
the westernmost one. [Bank.atLive](../../../Rule30/TrackQuorumBankWitness.lean)
checks that cell in the same sweep as the countdown. Toggling just
the final raw sample changes the first bit at every address of this
diagonal, so [Bank.catches](../../../Rule30/TrackQuorumBankDirect.lean) proves
rejection of the altered prefix. This is an integrity check. In
fact [Bank.installed](../../../Rule30/TrackQuorumBankPrefix.lean) proves that
by the time of a legal report the earlier site-zero samples already
identify the entire legal input word. Different valid inputs cannot
agree until the last tick and differ only in that final sample.

## A small exact run

[Bank.Demo.exact](../../../Rule30/TrackQuorumBankDemo.lean) verifies the
one-rule Queue with production 00 and input 1. Its first production
has C = 36 and its panel has P = 512. This small instance exercises
the same startup, diagonal meter and western-edge check. The
[Python replay](track_quorum_bank.py) takes one bit per tick from
the independently evolved physical row.

| Physical tick | Event |
| ---: | --- |
| 4,096 | Trial zero fails |
| 32,768 | The second trial estimates phase 7 and freezes the observed register |
| 36,353 | The auxiliary orbit agrees, so the input length is one |
| 147,968 | First generated zero, next delay 12,288 |
| 160,256 | Second generated zero, next delay 98,304 |
| 258,560 | Empty tape with a high western marker, the unique report |

```sh
python -m research track_quorum_bank --direct
python -m unittest discover -s tests -p 'test_track_quorum_bank.py'
```

The command without `--direct` runs smaller examples with the
earlier calibrated startup. The tests compare the eastern register
against full unedited rows, verify the diagonal against scalar
light cones, exercise the direct pilot with calibration disabled,
and corrupt the terminal bit in a calibrated example.
