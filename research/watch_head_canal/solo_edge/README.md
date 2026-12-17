# A Track bit crosses twenty listening returns

A physical [Track singleton](../../track/singleton/README.md) sample now enters a
[repeating listener](../solo_wait/README.md) at its exposed
eastern edge. Rule 30 carries it through **twenty 22-tick returns**,
generating a complemented bit and then a copy. Either generated cell
can individually override the outcome. Site zero breaks its 137-tick
rhythm exactly for a low source sample.

**This still selects a command in advance.** The twenty returns occur
after that single sample. They are not twenty new tag queries. The
result does not give one fixed installation that handles an unknown
halt time. Constructing an independent supply of successive genuine
tag events and proving silence through arbitrary waits remain open.

## What runs on one orbit

Choose the fixed Track payload P, input w, command k and spacing n.
Let T be that command's physical date and J the listener position
at T. The [installation](../../../Rule30/WatchHeadCanalSoloEdgeTrack.lean)
keeps the real Track program, its elapsed-time reads, a periodic
western tail and a blank eastern tail. The moving sample at T belongs
to the original clock. Only cells strictly west of that sample are
prepared for the handoff.

| Time | Physical site or word start | Event |
| --- | --- | --- |
| T | J+342 | Read the original moving sample b |
| T+22i, for i from 0 through 20 | J+2i | The same 92-cell listener |
| T+396 | J+188 | Rule 30 generates the complement of b |
| T+440 | J+164 | Rule 30 regenerates b |
| T+605 | J+55 | The high branch enters the permanent quiet lock |
| T+627 | J+57 | The low branch reaches B followed by `001` |
| T+638 | J+58 | The low branch launches C west |

The first handoff lands on the **rightmost bit of a complete second
receiver**. Everything farther east can be arbitrary. That receiver
also works by itself as a high-active detector. The longer receiver
uses its own generated complement as the input to the shorter one.
[Selected.low, high and handoff](../../../Rule30/WatchHeadCanalSoloEdgeResult.lean)
prove these claims. The two stand-alone installations ask opposite
questions at the same source command.

### Causal checks

[Intervene](../../../Rule30/WatchHeadCanalSoloEdgeEdit.lean) sets only the
generated bit at J+188 on the row at T+396. Setting it high causes
an alarm, and setting it low leaves the clock intact, on either
initial branch. [Decision](../../../Rule30/WatchHeadCanalSoloEdgePin.lean)
tests the second pin separately at T+440. Here low sends and high
suppresses. The six cells to its east can carry either of the two
naturally generated continuations. The proof handles both. The
ordinary installations contain neither edit.

## What a narrow moving reader misses

[Indistinguishable](../../../Rule30/WatchHeadCanalSoloEdgeRead.lean) compares
arbitrary low and high installations from the local input at J, with
independent eastern continuations. At each of 41 observations, every
eleven ticks from 0 through 440, the first **124 cells** at the moving
start are identical. This covers the 92-cell listener and 32 further
cells, including the entire earlier 22-bit test. On the last observation
the very next cell is J+164 and differs. The stationary detector still
separates the two cases.

The eleventh return uses a second bridge. The ten bits
`1110010001` after the listener lead to a bridge starting with
`0x0542ff139c3f7ff2a9c7f2a` in low-bit-first notation followed by
`110`. Eleven ticks later the listener has returned.
[Delay](../../../Rule30/WatchHeadCanalSoloEdgeDelay.lean) proves this extra
return separately from the exact table for the primary bridge.
Both branches later leave that table together. Their identical
22-bit readings do not contain the earlier listening key.

## Quantifiers and proof method

For every J ≥ 137 the local result needs the western plate and a
343-cell record starting at J. Its last cell is b. At tick 396 a
153-cell record starts at J+36. Its last bit is the complement.
[Step](../../../Rule30/WatchHeadCanalSoloEdgeStep.lean) checks only the uncertain
right edge at each eleven-tick step, while propagating the rest of the
known word directly. [Data](../../../Rule30/WatchHeadCanalSoloEdgeData.lean)
gives the initial records and the checked widths.

[Selected.terminal and family](../../../Rule30/WatchHeadCanalSoloEdgeResult.lean)
apply to the Track sender. For a qualifying execution ending at H,
each choice k = H−30, H−20 or H−10 produces the alarm on its own
installation. For the fixed interpreter and a fixed spacing n, the
machine halts exactly when **there exists a choice of k** whose long
installation alarms. This leaves the choice of k outside Rule 30.

## Replay

```sh
make orbit_fast
python -m research watch_head_canal_solo_edge
python -m unittest discover -s tests -p 'test_watch_head_canal_solo_edge.py'
lake build Rule30.WatchHeadCanalSoloEdgeResult
```

The raw replay starts at T. It exercises both input values and both
one-cell edits. At J=137 the first disagreement in every sending case
was observed 1,376 ticks after the local input. Lean proves occurrence
or all-time silence at every allowed distance. The raw tests compare
scalar and accelerated histories and all nineteen starting residues.
