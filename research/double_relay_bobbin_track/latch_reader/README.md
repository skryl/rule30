# A repeating three-hit signal on one moving Rule 30 reader

The eight-rule latch turns a simulated halt into a periodic stream of positive samples.
Its raw cyclic-tag queue stays nonempty forever. Starting at a phase-zero singleton,
the entire raw state returns after 40 commands, and the exact read block is

```text
1000000000100000000010000000000000100000
```

The high offsets are 0, 10, 20 and 34. The [three-hit detector](../three/README.md)
can issue a report when it sees a high and remembers highs 10 and 20
commands earlier. It needs neither the phase nor the width. Command counts
are zero-based. The physical sample times are unequal.

## One changed input letter

Use payload `010` for both branches. The first sweep keeps the even-indexed
letters. On the second sweep each discarded position writes zero and each
selected high writes the payload. The middle letter therefore controls
whether the second sweep restores all five letters or just two zeros.

| Initial word | After one sweep | After two sweeps | Later behavior |
| --- | --- | --- | --- |
| 00100 | 010 | 00100 | Full phase and raw tape return at command 184. No reports. |
| 00000 | 000 | 00 | Enters the phase-zero singleton at command 200. Repeats every 40 commands. |

[Pair](../../../Rule30/DoubleRelayBobbinTrackLatchPair.lean) proves both outcomes.
One binary letter uses one eight-bit X record, so changing the middle
letter changes two bits in the encoded tag input. This example is separate
from the large compiled controller layout.

For the second input the raw replay reports at commands 210, 220, 260,
300, 340, 380, … . The first report straddles entry to the repeating
orbit. Suppressing all reports from the reader to the detector for commands
0 through 279 leaves 300, 340, 380, … .

## General result and limits

* [Latch](../../../Rule30/DoubleRelayBobbinTrackLatch.lean) preserves at least half
  the letters each sweep. On an aligned selection it adds an initial zero
  and a trailing zero for each selected high. The [compiler](../../../Rule30/DoubleRelayBobbinTrackLatchCompiler.lean)
  accounts for those zeros. For a nonempty, safe controller input with
  nonempty live outputs, reaching any singleton is equivalent to controller halt.
* [Pulse](../../../Rule30/DoubleRelayBobbinTrackLatchPulse.lean) proves that the raw
  tape never empties and that three highs ten commands apart are impossible
  when every sweep starts with at least two letters. Every singleton reaches
  the recurrent phase-zero state within two sweeps.
* [Pattern](../../../Rule30/DoubleRelayBobbinTrackLatchPattern.lean) determines the
  four positive offsets. A triple starts exactly at offset 0 modulo 40.
  Any 60 consecutive commands in the recurrent part include a full triple.
  The 59 commands from offset 1 through 59 omit both the first high at 0
  and the last high at 60 of the next triple.
* [Reader](../../../Rule30/DoubleRelayBobbinTrackLatchReader.lean) transfers this
  result to the [moving Rule 30 sampler](../../../Rule30/DoubleRelayBobbinTrackQuietRetry.lean).
  `Latch.exact_train` gives a single onset valid for every sequence of
  finite retry counts. The sampler can miss arbitrarily many opportunities
  during a command before completing its read. Separately, a mask may
  suppress completed reads **after** the sampler updates its schedule.
  Suppression cannot cause a false positive. `Latch.detected` proves
  detection arbitrarily late if there are arbitrarily late clear windows
  of length 60. This includes any finite loss and allows infinitely many
  losses. Erasing offset 10 every period defeats this particular test.

The board is a finite patch on blank exteriors. The external reader keeps
unbounded elapsed-time and extent counters, updates them from each recovered
bit and the program, and changes its sampling site. Only the final three-hit
test is a fixed finite-memory device. A stationary detector remains open.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchPair
python3 -m research double_relay_bobbin_track_latch
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch.py
```

The full 40-bit block and both input branches use literal cyclic-tag
commands. A separate physical replay starts on the single-letter `0`
board and verifies the first 21 samples, including the entire first
triple. It evolves a closed 128-site moving band from the adjacent pair.
At command k the exact tap period permits reducing the total age modulo
2^(k+2). The three high contacts with retry counts k mod 3 are

| Command | Rule 30 tick | Physical site |
| ---: | ---: | ---: |
| 0 | 1 | −3 |
| 10 | 47,099 | 47,069 |
| 20 | 94,371,835 | 94,371,780 |

The tests also compare physical prefixes of both five-letter inputs
against their raw source. The proof covers all later commands.
