# Two literal digits determine one exact stationary alarm

On a family of [eight-rule](../../track/uniform/README.md) computations, Rule 30
compares two independent input bits **2,328 cells apart**. The
[Vane](../../track_chime/vane/README.md) controller at the west remembers whether
they agree. An alarm in column −884 recurs forever on equality and is
silent forever on inequality. The same orbit also carries the moving
computation. Its terminal triple occurs exactly on equality.

This is an early prediction from two input digits. No single initial
command identifies the answer on all four inputs. The stationary test
still has no wire from a later generated command, so it does not yet
solve the general halting problem.

## Four starts, one controller

All four rows have the same ultimately periodic western control and
zero eastern background. Use standard label 5 at sites 0–28. At
29–62 write the lowest 34 bits of 93,290,743,660, low site first.
Begin the actual Uniform encoding at 63. Its zero padding length
gives the header `101` at 63–65. Input positions 972 and 3,300
give the two variable sites 1,038 and 3,366. For each length there
are **no other differences**. Neither input has a second copy.

| Input digits | Cells 276–280 at tick 13,732 | Label at 14,562 | Alarm starts at −884 |
| --- | --- | ---: | --- |
| 00 | `01101` | 3 | 2,113,823 + 2,097,152k |
| 01 | `01011` | 13 | Never |
| 10 | `01011` | 13 | Never |
| 11 | `01101` | 3 | 2,113,823 + 2,097,152k |

Here k ranges over all nonnegative integers. Cell 278 carries
equality and 279 carries inequality. The gate reads equality, stores
it and bypasses all future requests. The result holds for every
start time of the dense and sparse versions of Vane's fixed detector.

A separate diagnostic flips only cell 278 at tick 13,732. On the
edited row each alarm outcome reverses, including the all-time
silence and exact dates measured from the original start. The
ordinary installations never use the edit.

## Why the eight-rule source agrees

The nonerasing Latch payload is `01001`. Start with the length
sequence L₀ = 19 and Lₕ₊₁ = 4Lₕ − 23. For m ≥ 0, start at
L₃ₘ₊₂, then apply these maps in order to get N.

    F(n) = 4n − 23
    E(n) = 8n − 46

    F, F, E, F, E

N starts at 743,002 and grows without bound. All input positions
are zero except the two independently variable positions. Three
sweeps select positions 4 modulo 8. Both variables are selected,
at indices 121 and 412 of the selected word.

* On 00 nothing emits a payload and the remaining zeros converge
  to a singleton.
* On 11 the first emission shifts the second payload five cells.
  The four highs now lie at 123, 126, 419 and 422. None survives
  both subsequent halvings. The remaining zeros converge again.
* With one high the surviving payload takes one of two routes.
  The indices go through 121 → 31 → 4 → 1 → 1 or
  412 → 103 → 13 → 4 → 1. Each reaches a word of length L₃ₘ₊₂.
  Further shortening preserves index 1 until length 19. The
  resulting trajectory enters a fixed ten-cell state without ever
  reaching a singleton.

The eight-rule compiler makes entry into a singleton sweep equivalent
to the terminal triple. Its first possible start j satisfies
j + 10 ≥ 8N. Thus the stationary prediction can precede an arbitrarily
late source event. Its input values agree with the comparison of the
externally read commands 7,776 and 26,400. Neither the external dates
nor the reader are used to operate the latch.

## Proof and replay

* [Sparse words](../../../Rule30/QueueVetoXnorLayer.lean),
  [selection](../../../Rule30/QueueVetoXnorDescend.lean),
  [live cases](../../../Rule30/QueueVetoXnorLive.lean),
  [first sweeps](../../../Rule30/QueueVetoXnorFirst.lean) and
  [source theorem](../../../Rule30/QueueVetoXnorSource.lean).
* [Kernel-checked contacts](../../../Rule30/QueueVetoXnorPanel.lean),
  [literal installation](../../../Rule30/QueueVetoXnorBoard.lean),
  [stationary alarm](../../../Rule30/QueueVetoXnorAlarm.lean) and
  [comparison of commands](../../../Rule30/QueueVetoXnorCompare.lean).
* [Diagnostic](../../../Rule30/QueueVetoXnorDiagnostic.lean) and
  [complete future trace](../../../Rule30/QueueVetoXnorResult.lean).

```sh
lake build Rule30.QueueVetoXnorResult
make orbit_fast preload_fast
python3 -m unittest discover -s tests -p test_queue_veto_xnor.py
python3 -m research queue_veto_xnor --full
```

The short replay runs the source sweeps and checks all four contacts,
ordinary gate returns and separately edited gate returns. The full
option also runs two complete returns and probes the first three
alarm windows on every ordinary input. The infinite claims use Lean.
