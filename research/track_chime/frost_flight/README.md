# A raw 11 packet breaks and the next one passes

On the [Frost](../frost/README.md) binary row each admitted
trial has a real westbound pair of adjacent ones. Both cells move
one site west on every ordinary tick until the first failed hop.
For **every live command** the first fresh admitted packet reaching
its failed contact passes through it. For the selected incoming
trial, this very same fresh packet also reaches and breaks at the
next command's deeper contact.

The moving pair, its break and the fresh passage are properties of
the unedited Rule 30 orbit. Admission, choosing the incoming trial,
and identifying a halt still require auxiliary logic. An unrelated
11 can form farther down the same line. The binary pair alone gives
no stationary test for halting.

## Following one trial

Trial n is admitted when n is divisible by the initial clock period.
At tick n+1 the two cells at n+14 and n+15 are high. On hop k
look at sites n+15−k and n+16−k at tick n+k. The pair is high
through k=7. Suppose the four cells ending at the pair read
`a b 1 1`. The following pair, shifted one site west, is exactly
`!a !b`. This is one application of Rule 30.

If the first failure is at hop 8+i, the failed contact has moving
ray number 2i when the eastern bit is low and 2i+1 otherwise.
The affected bit has a nine-sample diagonal trace. Move east one
site per tick and finish on that low. The trace is `111111110`.
Every clean contact instead gives `000000001`.

## What can and cannot come back

Take two separate diagnostic copies of the launch row at tick n.
Flip site n+15 on one and site n+14 on the other. In each copy
compare its fastest westbound ray with the ordinary run. Both
flips still have an effect on those rays at every successful hop.
At the first failed hop at least one loses its effect forever.
This distinguishes causal survival from a fresh accidental pair.
These flips are proof diagnostics, with no changes on the ordinary run.

For a command with appendant a, select incoming occurrence D(a),
zero-based, where D is the [octal encoding](../snap/README.md).
Use the empty appendant for a low head. Start from its break and
wait for the first *admitted* flight to reach that moving ray
again. It passes. Its first break farther on is the first visit
of the next command. More generally incoming occurrence
D(a)+k·8^length(a) supplies outgoing occurrence k. The physical
flight handles the gap between the selected occurrence and its
reply. The auxiliary filter still selects the occurrence.

The same auxiliary alarm proof works by driving the crossing with
the two packet bits, eight ticks later and eight sites east of
the previous raw contacts. Every admitted message, state update
and alarm trial is preserved. This observation does not supply an
autonomous binary filter or a binary stationary alarm.

## Checks

* [Raw](../../../Rule30/TrackChimeFrostFlightRaw.lean) and
  [Pair](../../../Rule30/TrackChimeFrostFlightPair.lean) prove the diagonal
  traces, moving pair and first break.
* [Cause](../../../Rule30/TrackChimeFrostFlightCause.lean) proves the
  fastest-ray characterization and the irreversible loss.
* [Release](../../../Rule30/TrackChimeFrostFlightRelease.lean) and
  [Commands](../../../Rule30/TrackChimeFrostFlightCommands.lean) prove
  the first fresh arrival and `Flight.nextFlight` for any live
  command of any table.
* [Report](../../../Rule30/TrackChimeFrostFlightReport.lean) verifies the
  crossing with the failed header as input and proves the
  auxiliary two-counter equivalence.

```sh
python -m research track_chime_frost --flight --count 3
python -m unittest discover -s tests -p test_track_chime_frost.py
```

Flight mode drives each writer from the raw missing high. It
checks both diagnostic copies and every admitted diagonal trace
in the simulated band. The ordinary output lines retain the old
contact coordinates. The extra line gives the failed hop's tick.
