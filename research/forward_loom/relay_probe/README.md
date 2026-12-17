# Relay on every tape with a physical generated input

`Rule30.ForwardLoom.RelayAll.Probe.exact` covers the program
`[1,1,01]`, slot one, all finite binary tapes. The marker is a one
at the head in that slot. The detector is always the word `0011`
on sites −2 through 1, tested every ordinary tick from zero.
A positive tape has a proved first tick. On every negative tape,
including the empty tape, that word never occurs there.

## One orbit

This variant of [RelayAll](../relay_all/README.md) uses a
moving Queue containing the actual input on **every** tape.
Its header is `1101`, split at widths `1,1,2`.
For every step before the input is exhausted, `transit` proves
the unique raw move and its positive duration. `moving` continues
to apply after this point as long as the source is active.

After consuming all n input bits, the head lies on the first
generated token. The two possibilities are T = `1` and U = `01`.
`endpoint` and `bit` identify a physical Rule 30 cell on this launch.
It signals high, after the fixed polarity correction, exactly
for a generated one. An empty batch gives the low alternative.
A 15-tick conversion creates the packet that enters the ternary
controller. `stateAt` gives its two actual indicator bits after
any prefix of commands.

The passive raw observer and the physical alarm agree by
`observer`. The observer supplies no controls to the alarm.
`protocol.simulation`, `initialized` and `launched` give
positive-duration simulation with no early alarm between steps.
The general `ProbePlan.Protocol` construction requires a timing
bound on a source mark as well as both alarm directions.

## What the controller knows

The starting orientation depends on n modulo 3 and the probed
cell. Two literal scans use exactly 2n + 2 transformations.
The first input one contributes no token test to either scan.
If that one occurs at slot one, it gives a direct mark, like
any later slot-one one. The first scan checks the remaining
token types for alternation. Failure persists. The second scan
checks for an odd number of remaining tokens, which closes a
safe cycle precisely when the first scan also succeeded. A
tape with no ones has no generated token and ends in silence.

For every suffix z the two inputs `100z` and `001z` have **the
same full physical script**, including all padding. Their launch
times differ. At their respective contacts, their two entire rows
differ at just one cell (`paired`). This is stronger than agreement
of the indicated output cells. For any m, take z = `(101)^m 1`.
The second input performs at least m + 1 writes of `01` before
contact and stays silent forever. The first input rings. Flipping
the single contact cell on that branch suppresses the alarm forever
(`family`). Conversely `necessary` proves that for **every**
unmarked tape which generated a nonempty batch, flipping its tap
produces a first hit. These interventions are diagnostics only.

## Timing and limitations

`firstBy` proves a first mark, if any, before 3n + 4 source steps.
An entire initial pass costs n commands and generates at most 2n
symbols. Once the new batch is checked, at most four more steps
suffice to expose a cycle mismatch. The switch uses a conservative
length-only identity budget B = 16 × 2^(30n + 36). `chronological`
places the first marked moving launch before the first data command.
With contact at tick t, the first positive alarm is at

```
t + 31 + 21736 × (1 + B + 2n + 2).
```

The selected contact is prescribed. Its time uses the input rank
and one pass of token production. The remaining tests are compiled
from the original input literals. The huge padding is finite. This
does not continuously monitor later generated heads or solve the
general cyclic tag problem.

## Finite checks

```sh
python -m unittest discover -s tests -p 'test_forward_loom_relay_probe.py'
python -m research forward_loom_relay_probe 1001 --tap
python -m research forward_loom_relay_probe 0011 --tap
```

The tests compare the controller with independent source iteration
through input length ten, skipping identity padding. The two listed
inputs contact at ticks 3,550,608 and 28,583,344. The moving Rule 30
upper strips at those contacts differ by bit zero only. The tap
check evolves those strips using their proved periods and checks the
15-tick physical conversion. It does not expand the full padded
controller. The all-tick result is in Lean.
