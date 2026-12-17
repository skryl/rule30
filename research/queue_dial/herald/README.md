# Variable launch dates at a fixed clock rate

The [Factor gate](../factor/README.md) can receive a bit from any of
**2ⁿ distinct live dates** while the clock period, scale, rank,
target site and receiver appointment all stay fixed. This holds for
every n, on both branches, with any compiled two-counter continuation.

Each of these dates is the first specified raw sample after the
generated command starts. The information distinguishing the dates
survives on its live tape. At every date in this family the earlier
cell controls the same late contact. An isolated change of that cell
reverses the late bit and invalidates every subsequent genuine command
at its normal date.

The stationary report still covers only the initial guarded drain.
The receiver uses a scheduled late appointment, and the clock rate
encodes information about the verdict. Authenticating the earlier
dates uses the moving route. The raw bit alone can repeat before the
command starts. We have no autonomous discriminator for a previously
unknown halt command.

## What varies

Take any even prefix u and any n-bit data word x. Append a block
`0011` for each zero of x and `1100` for each one. Hold u constant
when comparing the 2ⁿ dates. Use the ordinary Factor installation
with enough room for all the labels.

* [Escort](../../../Rule30/QueueDialHeraldEscort.lean) proves each block
  contributes exactly two high labels. This preserves parity and
  fixes the Factor multiplier independently of the data.
* [Decode](../../../Rule30/QueueDialHeraldDecode.lean) follows the
  complemented copy through the first two sweeps. Each new data
  block writes a literal payload next to an equal-width blank.
  Their order encodes the data bit.
* [Suffix](../../../Rule30/QueueDialHeraldSuffix.lean) places the whole copy
  behind the selected marker. [Tape](../../../Rule30/QueueDialHeraldTape.lean)
  recovers it after the moving eight-rule source consumes the prefix
  of that generated word.
* [Clock](../../../Rule30/QueueDialHeraldClock.lean) decodes the actual live
  tape from an ordinary sample date at fixed clock parameters.
  [Compiled](../../../Rule30/QueueDialHeraldCompiled.lean) proves the resulting
  injection for each fixed echo index on every compiled program.

Let k be the launch rank, R the ordinary clock period, S the dwell
scale, and b the binary code of the live tape. For echo index r the
ordinary date D satisfies

```
D = R · (2^k · (2b + 6 + 4Sk + 4r) − 1)
```

This is a verification formula. The Factor installer has no need to
calculate b. The [train](../../../Rule30/QueueDialHeraldTrain.lean) lies
strictly between the launch and the late receiver contact for every
r with `4r ≤ U`, with U as in Factor.

## What changes after a diagnostic edit

[Carry](../../../Rule30/QueueDialHeraldCarry.lean) allows the entire row at
and west of the early bit to be replaced. As long as the eastern
half-line is preserved, every later echo and the late contact equal
the replacement bit. [Fault](../../../Rule30/QueueDialHeraldFault.lean)
specializes to a single flip. At every subsequent live launch the
moving-band test rejects **every** proposed tape for the correct
rank, including the original tape.

An early edit can also disturb the receiver's western field.
Only the separate single edit at the late contact has a proved
effect on the stationary report. Ordinary execution uses no edits.

[Series](../../../Rule30/QueueDialHeraldResult.lean) gives the full family.
Varying u can change the rate but preserves the late appointment
when widths agree. Odd u drains and reports. Even u restores the
program and the gate remains silent through every resumed computation.

## Checks

```sh
lake build Rule30.QueueDialHeraldResult
python3 -m research queue_dial_herald
python3 -m unittest discover -s tests -p test_queue_dial_herald.py
```

For payload `01` and continuation marker `1`, the replay found
eight distinct early dates for each prefix `00` and `01`.
Each case uses rank 18,920 and the same 1,902,007-bit appointment.
The replay runs the literal source, checks the dates in clock periods
and tests a reduced receiver with the native runner. The full physical
result is proved in Lean.
