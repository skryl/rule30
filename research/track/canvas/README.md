# A bounded eight-rule queue in a stationary register

This construction implements two small programs from the [eight-rule compiler](../signal/README.md).
For either program the only variable cells of the initial Rule 30 row are
sites 1954 and 1955. The run uses no later writes. Two alternating
16-entry maps update a physical register indefinitely. A fixed spatial
word is present exactly at visits where the simulated tape is empty,
including every later visit once the machine has stopped.

**Scope.** One update consumes an entire generation of the source queue.
The register compresses a closed set of 16 states per alphabet. For
example, 84 source bits fit into a state distinguished by four raw
cells because there are only four possible first-generation words.
This is a finite implementation with a feedback test, not a general
eight-rule interpreter. It neither stores an independent bit per source
position nor performs a separate physical update for each pop.

## What is executed

Write `X(0)=10000000`, `X(1)=01000000`, `Y(0)=00100000`,
`Y(1)=00010000` and `Z=0000`. Extend X and Y by concatenation.
Choose P equal to `00` or `01`. Each step pops a bit, appends the
indicated word if the bit was high and advances the cursor modulo eight.
The empty queue stays empty.

| Cursor | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Append | Y(0)Z | Y(1)Z | X(0) | X(1) | Y(0)Z | Y(P)Z | ε | ε |

Start at cursor 0 with X(00a000b), where a and b are the two literal input
cells in order. A generation takes as many pops as the tape length at
its start. Each of the seven X letters generates one Y letter and Z,
raising the length from 56 to 84. Those twelve-bit records alternate
their starting cursor between 0 and 4. Only the even-numbered records,
starting at 0, write X letters. The next tape is therefore X(0a0b) at
cursor 4. Its successor is

    Y(0) Z Y(Q(a)) Z Y(0) Z Y(Q(b)) Z

where Q(0) is `0` and Q(1) is P. This has length 48, 56 or 64.
Its next generation is X(Q(a)Q(b)). With P equal to `01` and input
`11`, this recreates X(0101) at cursor 4. This cycle returns every 96
source commands from command 140 onward.

[TrackCanvasSource](../../../Rule30/TrackCanvasSource.lean) lists the
closed X language in `book` and generates the Y language by a pass.
The two alphabets use distinct physical state codes. The X to Y map
does not depend on P. The Y to X map depends on P. Neither depends on
the selected input, a predicted halt date or an online source computation.
[TrackCanvasRun](../../../Rule30/TrackCanvasRun.lean) proves these
transitions for every state and relates every visit to exactly the
source command count consumed so far.

## What a stationary observer can see

The [station](../../../Rule30/TrackCanvasStation.lean) combines the
[four input wires](../../hidden_tile/holly_apex_socket/README.md)
with a [register that takes a 16-entry map](../../tag_relay_apex/bridge/README.md).
A single periodic-background encoding works for all four inputs for
each P. The two maps alternate every 541,678 ticks. This is the period
of *visits*, not a claim about the spatial period of the initial row.
Visit n occurs at tick `4714 + 541678 n`, counting from n = 0.

* At visit + 663 read sites −518, −458, −361 and −365 in that order
  to recover the four bits of the register, least significant first.
  The first pair at visits 0 and 2 equals ab. The middle pair at visits
  1 and 3 equals ab. This is proved directly on raw cells in
  [TrackCanvasResult](../../../Rule30/TrackCanvasResult.lean). The
  same correspondence continues through every visit on the looping
  `01` / `11` run.
* The [spatial detector](../../tag_relay_apex/stamp/README.md) compares
  a fixed 149,990-cell word on sites −149961 through 28. At **every
  ordinary tick**, from startup, this is true exactly at empty visits.
  The detector has no input, clock or register decoding logic.
* Alternatively the [column detector](../../tag_relay_apex/beacon_long/README.md)
  uses only site −884. A test starting at t compares `0111001` and
  requires 372 further highs at fixed offsets within 146,969 ticks.
  The successful **starts** are exactly the empty visits plus 2,109.
  A listener needs to wait for the last required sample.

[TrackCanvasClock](../../../Rule30/TrackCanvasClock.lean) solves the
recurrence, and [TrackCanvasDates](../../../Rule30/TrackCanvasDates.lean)
counts source commands. These formulas play no role in the installation.

| P | ab | First empty after this many source pops | First empty visit | First spatial match |
|---|---|---:|---:|---:|
| 00 | 00 | 280 | 8 | 4,338,138 |
| 00 | 01 or 10 | 328 | 10 | 5,421,494 |
| 00 | 11 | 376 | 10 | 5,421,494 |
| 01 | 00 | 280 | 8 | 4,338,138 |
| 01 | 01 | 336 | 10 | 5,421,494 |
| 01 | 10 | 376 | 12 | 6,504,850 |
| 01 | 11 | never | never | never |

## Perturbing a generated word

A separate diagnostic tests whether two **intermediate** bits affect
what the next pass writes. It starts with the unedited `01` / `11`
run. Choose any visit n = 3 + 2k. In the 64-bit generated Y queue the
two variable letters occupy positions 20–27 and 52–59, indexed from
zero. At visit + 439,801 the two physical contacts at 42489 and 42490
are high. For k = 0 the tick is 2,069,549.

Replace just these two contacts by u and v. The
[170-tick landing proof](../../../Rule30/TrackCanvasLanding.lean)
covers all four possibilities with arbitrary eastern continuation.
[TrackCanvasContact](../../../Rule30/TrackCanvasContact.lean)
propagates the change to the next visit, 101,877 ticks after the edit.
The first pair of raw register bits 663 ticks later is uv. The next X
queue is exactly X(0u0v), as if the two Y letters had been replaced
by Y(u) and Y(v) before their consumption. A change of one letter
means changing a one-hot record, not toggling one bit of the source tape.

[TrackCanvasFeedback](../../../Rule30/TrackCanvasFeedback.lean)
proves that every subsequent visit follows that modified source and
that the spatial alarm is correct from the edit onward. The first match
after a change to `00`, `01` or `10` is respectively 6, 8 or 10 visit
intervals after the next visit. Keeping `11` makes no change to the row
and the alarm stays silent. These edits are a causal test only. The
ordinary installations never receive them.

## Reproduce

From the repository root, run

```sh
lake build Rule30.TrackCanvasResult
python -m unittest discover -s tests/python/track -p test_track_canvas.py -v
python -m research.track.canvas.track_canvas 11 --local
```

The [tests](../../../tests/python/track/test_track_canvas.py) check
both sets of 32 gate transitions against literal one-bit source steps,
counts and all four small landings. For full finite-cone runs use

```sh
make orbit_fast preload_fast
python -m research.track.canvas.track_canvas 11 --visits 4
python -m research.track.canvas.track_canvas 11 --visits 4 --replace 01
python -m research.track.canvas.track_canvas 00 --visits 8
python -m research.track.canvas.track_canvas 01 --visits 10
python -m research.track.canvas.track_canvas 10 --visits 12
CANVAS_FULL=1 python -m unittest discover -s tests/python/track -p test_track_canvas.py -v
```

The first argument gives the two input bits, `--payload` defaults to
`01`, and `--visits` is the last zero-based visit. The longest commands
can take many minutes. The replay builds only the western prefix needed
for these finite cones using the same two maps for every input. It checks
the packet, four register bits, intermediate messages and spatial word
at the indicated dates. For example, the ordinary `11` replay through
visit 4 gives register values 3, 7, 7, 6, 7 and lengths 56, 84, 32, 64,
32. Replacing the pair by `01`, `10` or `00` changes the last register
value to 6, 5 or 4 respectively. The all-tick exclusion of spurious
matches and the infinite recurrence are Lean results. Finite replays
check selected cones only.
