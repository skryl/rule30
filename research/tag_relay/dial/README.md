# Reading a Holly return without a clock

**Exactly 69,537 consecutive samples suffice** at site −850 to
identify which exchanged [QueueVeto tape](../veto_fixed/README.md)
ran, starting anywhere after the critical deletion. No gap lengths,
turn boundaries, program phase or register values are supplied.
Every shorter length can give identical observations on the two
different inputs at the same start time.

The [lower and upper bounds](../../../Rule30/TagRelayVetoDial.lean) hold for
the indefinite installation and for a common pair of fixed backgrounds.
For the finite one, allow any start between the critical deletion end
and 902 ticks past the final return, inclusive. This range includes
the final return itself, even at q = 0. For the lower bound choose
q = 2 and start just after the first different pulse. The next
different sample arrives exactly one whole period after the first.

This is a result about the [marked phase-four event](../../queue_veto/overview/README.md).
The original stationary control has a limitation for emptiness.
It sends the same quiet pulse on 00, 10 and 11, even though the
queue on 10 keeps running.

## One block of samples

Set P = 69,537. The proof uses only the following constraints for
each return. Everything outside them can vary.

* Site −850 is low at local tick 902.
* At ticks 965+u with 0 ≤ u ≤ 52,117, it follows the known period-101
  stock trace. The one exception, u = 326, is low exactly when the
  incoming label is 4.

A P-sample observation contains one occurrence of every local
phase. Index it cyclically, so samples at the beginning of the block
can supply information about the end. Try each possible location p
of tick 902. The [sparse test](../../../Rule30/TagRelayDialSparse.lean)
checks only the following 178 positions relative to p.

| Required sample | Relative positions |
| --- | --- |
| 0 | 0, 390, 431, 440, 18,267, 18,308, 18,317 |
| 1 | 101j for 1 ≤ j ≤ 171 |

Exactly one candidate remains. The two triples of low bits distinguish
phase modulo 101 inside the known stock interval. A candidate shifted
by whole 101-tick periods either disagrees at its own blank or
requires a one at the true blank. The starting phase is
(902−p) mod P. Read the pulse at (p+389) mod P. It can belong to
either of two consecutive turns, even when their programs differ.
Cyclic indexing is only on the observed samples. The cellular
automaton runs on an infinite row.

[Dial.Segment.decode](../../../Rule30/TagRelayDialRead.lean) proves the
executable decoder from the stated constraints. [Dial.stream](../../../Rule30/TagRelayDialStation.lean)
applies to arbitrary checked controls. It includes initial delays up
to 16,454 ticks, and the underlying window theorem covers accepted
edits and finite releases. [Dial.rolling](../../../Rule30/TagRelayDialSticky.lean)
applies the decoder at **every tick** to the most recent P samples.
On the indefinite two-cell installation it first reads high at
78 + P(N+5) + 1291 exactly when ¬a ∧ b and stays high thereafter.
Otherwise it stays low forever. The ordinary short and long spatial
detectors remain separate physical patterns.

## Reproduce

```sh
lake build Rule30.TagRelayDialSticky
python3 -m unittest discover -s tests -p test_tag_relay_dial.py -v
TAG_DIAL_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_dial.py -v
python3 -m research tag_relay_dial sensor-block.txt
```

The input file has P consecutive binary samples, earliest first.
The Python implementation checks all candidate positions in parallel
with integer bit operations. Tests randomize unprotected samples and
check raw Rule 30 orbits with changing controls. The extended test
uses the real 33-return installation and cancels its first renewal
at x = 1184. It checks blocks crossing the edited turn, initialization
and the last release.
