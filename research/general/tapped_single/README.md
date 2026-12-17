# An ordinary write followed by one physical change

`Rule30.TappedSingle` verifies a specific example of the recurrent
prefix in [TAPPED_FLOW.md](../tapped_flow/README.md). Work in the frame moving
right by one cell per tick. The program is the initial ruler phase 36.
Its first four destinations are B, B, D, D, with 23 local periods
per operation. At every launch the fourth operation toggles the
physical cell −18. The result at −18 controls the fifth operation.

Compare rounds 32d+11 and 32d+30 for any d starting from zero.
At the fifth read, **cell −18 is the only difference anywhere from
−27 to the right**. The first run selects D, the other selects B.
At the end of the equally long write, both destinations differ.
The new bit at −22 changes the sixth destination in turn. The
sixth writes are valid in both runs. Their durations can differ.

`Rule30.Ruler.Tapped.Flow.Demo.relay` checks this directly with a
diagnostic copy. Flip just the single cell −18 in the first run at
that read, and the next two selections agree with the second run.
The other cells outside the compared suffix cannot influence any
of these reads or writes. Both original rounds belong to one
unmodified orbit.

The grid proofs check a 60-cell band with a repeating right
exterior, using 64 lanes in parallel. The proof of `position`
identifies the actual ruler contacts through tap 12. The example
uses the same deterministic inspection rule as the general prefix.
