# A three-input detector from literal Queue taps

Let i be the initial register site of a [switch](../../forward_loom/switch/README.md)
and place the following 39-bit word at i+8, low bit first.

    0x7d3a905f68 XOR (4096 a + 32 b + c)

With fixed suffix, changing any one of the three input bits changes
exactly one cell in the entire initial row. At period 64 these cells
are Queue taps 1, 4 and 7. The physical polarities are ¬a, ¬b and c.
For every finite suffix u the word is the moving ray starting at
0x7d3a95a400 after 64 times the launch age of abc u modulo 256.
The raw table reads 01 with appendant lengths 1, 1 and 0.

At tick 23 the two register sites i+4 and i+2 hold ¬a ∧ b ∧ ¬c and c.
The third state occurs for c, the first for 010 and the second in
every remaining case. The transition works with any list of at least
five raw letters. The first state after L letters gives a first
stationary 0011 at sites −2 through 1 at tick 5434L + 39. Both
other states stay dark forever. Run `python -m research compass_queue_flare_three`
to replay the eight rows for six swaps. Only 010 fires, at tick 32643.

## Source and scope

`Triplet` uses cyclic rules (0, 1, ε), marking a one at phase two.
The controller takes u alone. It accepts the third state, accepts
the first if the suffix length is two modulo three, and rejects the
second. Each phase-two one in u forces acceptance. With k initial
identity transformations the first alarm time on acceptance is

    21736 (k + |u| + 2) + 39.

Every unmarked tape, including the empty tape, stays dark forever.
The converse holds for every abc u with |u| equal to two modulo
three and no phase-one ones in u. Tape 00001 shows why the condition
matters. The suffix writes a one at step four and the source marks it
at step five, but this circuit stays dark.

For input 010 u with |u| equal to two modulo three and no phase-two
ones in u, the source first marks the generated one exactly at the
end of the initial pass. This claim allows phase-one ones in u.
For u equal to (100)^n 10 the tape then holds the one followed by
n+1 zeros. Changing the first bit from zero to one suppresses the
alarm and prevents the mark for all n. Changing the third bit can
give a direct mark instead.

`Triplet.machine` inserts k = 2^(6 (|u| + 3)) identity transformations.
`Triplet.chronological` proves that the actual marked launch on that
same row precedes the first data command, which precedes the first
alarm. The two register bits retain their values through the delay.
`Couple.Answer` turns this timing and the raw observer into a
positive-duration simulation, with the clock's own period for each
move. The three inputs entered at tick 23. The delay establishes
ordering and does not sample the later generated cell.

The Lean entry point is `Rule30.CompassQueueFlareThreeExamples`.
The eight exact initial rows, header checks and finite source
comparisons are exercised by `tests/python/compass_queue/test_compass_queue_flare_three.py`.
