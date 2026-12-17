# A clean order comparison controls a later Bobbin write

Two independently encoded integers i and j determine the fate of a
separate four-residue word. For every i and j, an unmodified run of
[Bobbin](../fifo/README.md) on X/Y input can do all of the
following.

1. Compare i with j. Both clock pairs disappear. The result is five
   copies of residue 0 for i ≤ j and no residues otherwise.
2. Hold this result for an arbitrarily long wait chosen in advance.
3. Release the result into the input of a new write. It can change
   the write phase on any supplied suffix. Using the same suffix
   2222 for both outcomes, the source empties exactly when i ≤ j.

The signal has no debris. Its phase at every generation boundary
is zero until release. Thus independent comparisons can run side by
side and feed a later device. All claims here are about the tag
source. The times below are binary source commands.

## What the two clocks do

Use the [FIFO of absolute one positions modulo five](../fifo/README.md).
The write position q starts at zero. One sweep consumes exactly the
current tape. Use the depth substitution H(0) = 0 and H(3) = 333033.
A pair of timers

    H^d(3^k)    data    H^d(3^(5−k))

exposes the data to phase k on sweep d, counted from zero. Before
that sweep, one layer of H comes off each timer at each pass. On
the selected sweep each 3 advances q by one and writes no high.
The right timer restores q to zero if the data preserved their
incoming phase. The construction below uses three nested pairs.

| From inside outward | Phase k | Depth d |
|---|---:|---:|
| Integer i | 3 | 2i |
| Suspend at j | 2 | 2j+1 |
| Restore at j | 3 | 2j+3 |

Start the innermost payload at 11111. It alternates with 22222.
When i ≤ j, the inner pair fires first. It turns 11111 into 00000,
which persists. The subsequent phases 2, 0, 3 turn this temporarily
into 22222, then 11111 and finally 00000 again.

When i > j, the payload is 22222 as the outer intervention starts.
Phase 2 makes it 33333. Those five threes disappear on the next
pass and leave q unchanged. Crucially, **both unfinished timers
resume correctly**. A lifted timer letter 0 or 3 becomes 2 or 0
under phase 2, then 1 or 0 under phase 0. Phase 3 restores the
original 0 or 3. Thus three sweeps remove exactly one level of H.
The delayed timers eventually fire around an empty word.

[Race](../../../Rule30/ForwardLoomBobbinRace.lean) and
[RaceGate](../../../Rule30/ForwardLoomBobbinRaceGate.lean) prove this for
all depths. A common read time n can be any integer with n ≥ 2i+3
and n ≥ 2j+4. Neither timer consults the other integer. One can
choose n = 2N+4 using only a shared upper bound N. Without a
release, the unwrapped comparator itself empties iff i > j.

## A separate target and one generated high

Add an outer pair at depth n with phase 4. Place an independent
delayed target after it. Upon release, 00000 becomes 44444, then
2323232323, then 12340. The empty outcome stays empty. The lone
3 in 12340 makes the actual write on the target start at phase 1.
Otherwise the target sees phase 0. [RaceWrite](../../../Rule30/ForwardLoomBobbinRaceWrite.lean)
proves this last assertion for any target.

For target 2222 the complete generated binary tapes at that point
are as follows.

    i ≤ j    01000001000001000001000001000000100001000010000100
    i > j                                  00100001000010000100

The positive tape has 50 bits and the negative one has 20.
The four target entries write 2222 in the positive case and 1111
in the negative case. The positive run first empties **239 commands
after the 50-bit tape arrives**. The negative tape repeats every
40 commands. In a diagnostic run, erase just the high at index 13
of the generated 50-bit tape. The target now writes 1111. After
eight more sweeps the FIFO has q = 4 with the single residue 4,
which guarantees permanent survival. [RaceFocus](../../../Rule30/ForwardLoomBobbinRaceFocus.lean)
checks the exact arrival, first exhaustion and edited control.

The initial word uses one fixed six-record substitution for each
residue. Put one Y after (r+3) modulo five copies of X in a group
containing five X and one Y. End the entire word with four X and
one zero. Two sweeps install the intended residues at q = 0. Like
the depth comparison, this family grows exponentially with timer
depth. Aligning by sweep does not align absolute command times.

With the same release depth 5, the pair (0,0) reaches the 50-bit
tape at command 1470835 and empties at 1471074. The pair (1,0)
reaches the 20-bit tape at command 1481590.

    python -m research forward_loom_bobbin_race 0 0 --at 5
    python -m research forward_loom_bobbin_race 1 0 --at 5
    python -m unittest discover -s tests -p test_forward_loom_bobbin_race.py
    lake build Rule30.ForwardLoomBobbinRaceFocus
