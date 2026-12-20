# Changing a generated record

The [mixed-input source](SHUTTLE.md) admits two different causal
checks. One follows a single new cell into four new output marks.
The other follows a **complete encoded record** through every future
tick, including the stationary halt signal. All edits occur on separate
comparison orbits.

For a later one-cell change that does reach the entire alarm, see
[the moving cursor](SWITCH.md). It takes place while the trit register
is processing that letter, well after the first three rows.

## A fresh one-to-four transfer

The observation at tick 60 uses a return of the command packet along
right-moving rays. To distinguish new computations from these returns,
read the first three configurations at ticks 0, 1 and 54 instead.
With m packets and ticket k, let A = 1 + 110m − 326(8k + 1).
Offsets in the following table are relative to A + t at tick t.

| Tick | Observed epoch | Offset of each possible high |
| --- | --- | --- |
| 0 | Input | 176 |
| 1 | X1 | 174 |
| 54 | Y0 Y1 Y0 Y1 and four zeros | 98, 99, 100, 120 |

The input at offsets 174, 175, 176 is `00b`. One Rule 30 step puts b
at physical site A + 175, which was low. The four Y positions have
the following history.

- Initially both the target physical sites and the initial positions
  of the four moving rays read `1000`, independently of b.
- At tick one the four moving rays read `1011`, still independently of b.
- At tick 54 they read `bbbb`.

On a copy, change just the source high at tick zero or the new X1
high at tick one. The four later bits now give four copies of the
opposite value. This works in both directions and the 32 padding
positions are still zero. [Fan.history and Fan.causal](../../../Rule30/LampStopShuttleFanPath.lean)
verify the local transfer. [Fan.early](../../../Rule30/LampStopShuttleFan.lean)
identifies all three observations with the literal tag program.

Changing one mark can damage the downstream command packets. These
single-cell checks alone establish the transfer through epoch two.

## Propagation all the way to the alarm

There is a stronger result when a comparison respects the physical
code. At every age t from 0 through 60, each variable ticket occupies
a fixed 2728-cell band. Only two patterns can occur there. They are
the same at every input position and length for that age. Bands are
disjoint, with starts 5216 sites apart.

For input letter j, define F = 1 + 110m − 326(16(j + 1) + 7).
The band runs from F − 2994 through F − 267. The codeword
can be computed independently of every other letter, starting from
just ten packets. In execution order use command 1, the eight commands
of the selected ticket, then command 0. Place these in reverse order
from F − 3260 to F − 1, evolve them t ticks and take the band.
Its entire past cone stays inside the ten packets. The first and last
packets are constant across all letters.

In particular, at tick 54 **one of the four Y marks determines the
whole 2728-cell codeword**, including its redundant bits and its fixed
background. Replacing any chosen subset of records by their alternate
valid codewords produces exactly the corresponding unedited run at
that time, everywhere on the infinite row. Consequently every later
Rule 30 cell agrees with that run. The receiver has seen no earlier
hits. Changing one complete record reverses eventual exhaustion and
the full periodic alarm train.

[Relay.result](../../../Rule30/LampStopShuttleRelayResult.lean)
also covers Sail. A complete replacement at tick 54 changes the
simultaneous epoch-two, three and four displays and the full
stationary decision. For a fixed input length L and a fixed amount
of padding, fewer than L initial site probes always leave both
outcomes possible.

The [fixed code](../../../Rule30/LampStopShuttleWindow.lean),
[record substitution](../../../Rule30/LampStopShuttleRecord.lean)
and [alarm comparison](../../../Rule30/LampStopShuttleInfluence.lean)
theorems quantify over all input lengths. They do not require a
physical device to perform these diagnostic replacements.

| Record age | Differing cells per changed record in replay |
| --- | --- |
| 0 | 328 |
| 1 | 376 |
| 10 | 200 |
| 54 | 360 |
| 60 | 328 |

For example, at tick 54 switch the second variable ticket of
`01011` to get the physical code for `00011`. The original orbit
is silent forever. With the 360 changed cells the first pulses come
at 20973, 20990 and 21007. Reversing the comparison eliminates all
pulses.

```sh
python -m research.general.lamp_stop.records 01011 00011
python -m research.general.lamp_stop.records 00011 01011
python -m unittest discover -s tests/python/general -p test_lamp_stop_records.py
```

The packed runner checks the exact raw transfer, band contents,
later streamed tape and every detector tick in a finite interval.
The Lean proofs supply the infinite-time conclusions. The source
halting law remains parity, and these comparisons do not supply an
autonomous mechanism for rewriting an unbounded tape.
