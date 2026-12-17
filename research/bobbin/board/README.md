# A returned X and the limits of the five-rule receiver

One [five-rule Bobbin](../../forward_loom_bobbin/fifo/README.md) command on generated
data now writes a whole X = `01000` when two arbitrary equal-length
operands agree. Its high returns to the moving Rule 30 queue head
before exhaustion. If they disagree, that command skips, and the
number of high symbols grows without bound. The fixed detector is
**01 at sites 0 and 1**, enabled from initialization, with no edits
or feedback. The effective simulation has a fixed period-533 western
background and a zero eastern background.

The [same installer](../../queue_veto/compare/README.md) places a redundant copy of
the literal operands in an equality circuit and schedules one test.
Its first alarm, whenever one occurs, has a computable upper bound
from the raw finite patch. This excludes a universal halting
reduction through this installer and detector. The unrestricted
five-rule source remains open.

## A full write on the moving queue

[Return](../../../Rule30/BobbinBoardReturn.lean) keeps the two independent
operand fields of [Lace Mark](../lace_mark/README.md) and replaces the
common suffix. For n pairs, concatenate the two 35-slot fields of
each pair and then

```text
011100001110001000  1^(20n)  0000101100
```

As before, substitute X for 0 and Y = `00100` for 1, then append one
zero. The source length is 450n+141. This prescription uses only
literal slots, complements and the input width. It never counts
disagreements during installation.

Let m count disagreements, J = 1300n+367 and L = 40n+15.
The three preceding single-zero writes put the new appendant at the
desired phase. Every disagreement advances the marker by twenty
commands into a common zero margin. At J, the command is in phase two.

| Case | Queue length at J | Head | Write | Subsequent source run |
| --- | ---: | ---: | --- | --- |
| m = 0 | L | 1 | X | First empty at J+L+7 |
| m > 0 | L+5−5m | 0 | empty | At sweep 5+3r, exactly (2r+2)·5m highs |

On equality, one of the other highs is still ahead of X. It writes
a single zero. At command J+L the queue is exactly `010000`, the
five cells of X followed by that zero. At J+L+1 the moving parser
uniquely reads `10000`. This high writes one zero, leaving five
zeroes and no further work. The [receipt proof](../../../Rule30/BobbinBoardReceipt.lean)
identifies the actual FIFO append and its later consumption.

On a mismatch the first four sweeps instead produce a list of 5m
copies of the pair (1,2) followed by a single 3, in the
[residue representation](../../forward_loom_bobbin/fifo/README.md). Write phase
three maps (1,2) to (0,4). Consuming the 3 restores write phase four.
Each triple of sweeps adds one high of residue 1 before every
surviving 0 and every surviving 4. The [growth proof](../../../Rule30/BobbinBoardPair.lean)
is independent of the number of subsequent sweeps.

The [installer](../../../Rule30/BobbinBoardInstall.lean) uses the common
offset k = 2^(L−2). On equality, the local sender completes during
the selected write. The first stationary report occurs strictly
after the return and actual exhaustion. Failure of the 13-tick
recurrence at site zero is equivalent. The [summary](../../../Rule30/BobbinBoardResult.lean)
also gives an exact interval of working offsets and proves that
distinct inputs yield distinct physical rows, including across
different widths.

## An obstruction visible in the raw finite patch

For every `QueueVeto.Compare.Board`, even without a matched source
tape, let U = 2^(J+16), F = 4U and
T = U(9+4(2^L+k))+2. The final high in the unedited initial row is
at the last high of the raw program header. Its coordinate R and
the first possible alarm date D satisfy

```text
R = 40T + 2F + 62n + 111
D = 130T + 201
13R − 4D = 26F + 806n + 639 > 0
```

Consequently a report must occur by floor(13R/4) or never.
The slope 13/4 is sharp, even allowing any fixed additive slack
and restricting to the new successful early full writes. Their
widths grow while the gap divided by R goes to zero.

A compiler need not expose the installer or even R. For any finite
presentation with periodic exteriors, the last high cannot lie
in the eastern periodic tail. The exclusive right endpoint of the
finite data is enough. [Window](../../../Rule30/BobbinBoardWindow.lean)
checks a shrinking light cone through this deadline, with a verified
Boolean result. [Span](../../../Rule30/BobbinBoardSpan.lean) turns any faithful
compiler from CM2 into these rows with this detector into a halting
decider. The external [undecidability theorem for CM2](https://doi.org/10.4230/LIPIcs.FSCD.2022.16)
therefore excludes a total computable compiler of that form.
The same argument applies to the equivalent recurrence failure.

## Source restrictions and exact retiming

The date of an empty launch i is 5·2^(i+16). For any certified
`Board.Witness`, if the source ever empties, it empties by

```text
H = J + floor(log2(26(9+4(2^L+k))))
```

In fact this is the largest possible command number whose empty
launch precedes D. [Dates](../../../Rule30/BobbinBoardDates.lean) also gives
a logarithmic command bound from the finite patch endpoint alone.

There is a stronger restriction if the sender starts before the
selected command finishes. On a positive branch, take the tape V
immediately after command J. **Every high on V must occur at phase
three.** Every later productive command therefore writes just a
single zero. At most six such writes remain. The bound drops to
five after any earlier append, including every generated test.
A phase-four positive test is impossible under this timing.

The reason is that D must be less than 130 times the launch date
of J+1. Comparing binary launch ages leaves at most six further
symbols of production. The [first two waves](../../../Rule30/BobbinBoardTail.lean)
then permit only phase-three symbols or one isolated high producing
a full word and one final single-zero write. The latter high has
to sit at least three places back from the tape end. This forces
its [binary age](../../../Rule30/BobbinBoardAge.lean) too low for the extra
work. The last zero of every previously generated appendant gives
the [improvement to five](../../../Rule30/BobbinBoardGenerated.lean).

For a matched positive tape the conditions are sufficient as well.
Let i = J+1+|V|+number of highs on V. In addition to the phase
condition, the [exact offset test](../../../Rule30/BobbinBoardOffsets.lean)
is

```text
2^(i−J) ≤ 26(9+4(2^L+k))
2^L + k ≤ body(V)
```

Here body is the bijective binary queue value. The first condition
places actual exhaustion before the report. The second finishes
the sender during the selected command.

[Sharp examples](../../../Rule30/BobbinBoardEvidence.lean) attain both bounds
on physical installations. Two 73-bit tapes differing only at their
first symbol reach the same 25-cell width at command 82. A high
writes X and has five single-zero writes remaining, with first
exhaustion at 117. A low skips and enters a ten-command cycle at
108. A separate literal head attains six. The early condition
matters. A delayed phase-four installation in
[Offsets](../../../Rule30/BobbinBoardOffsets.lean) admits further full writes.

Finally, [Cover](../../../Rule30/BobbinBoardCover.lean) shows why existence
of a matched receiver alone imposes no useful source restriction.
Every tape containing a high can be prefixed by 85 silent commands
without changing its subsequent trajectory. A fixed negative
receiver at 83 works exactly on nonhalting tapes. A positive
receiver at the first high works for some offset exactly on
halting tapes. Selecting a certified receiver would already decide
the answer. This leaves open both unrestricted source behavior
and new physical receivers without this scheduling constraint.

## Checks

```sh
python -m unittest tests.python.bobbin.test_bobbin_board
python -m research bobbin_board 101 101
python -m research bobbin_board 101 001
```

The Python replay checks exact source commands, independent sweep
dynamics and symbolic dates. The Lean root
`Rule30.BobbinBoardResult` includes the physical Rule 30 proofs.
