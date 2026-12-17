# One receiver for arbitrarily late data

A fixed **32-cell Rule 30 receiver** can wait for a message at an
arbitrarily large distance. An ordinary cell signals the exact arrival.
The next cell holds the payload. Sixteen ticks later another raw cell
holds its complement. Nothing acts on the row after initialization.

The construction also supports a different read mode. A receiver
compiled for two phases of a live growing register can tell them apart
and store the answer indefinitely. The entire source keeps running.
Either kind of read can feed a programmed sequence of two-input gates.

## The 32-cell experiment

Place the following bits at sites −17 through 14, in order.

    00001100001001100000000000000001

Choose any positive multiple n of 2,048. Place 2n−2 zeros next, then
10 for payload 0 or 01 for payload 1. The suffix is arbitrary. Blank
tails work at both ends.

| Ordinary site | Tick | Observation |
| --- | --- | --- |
| 14+t | Every t before n | High |
| 14+n | n | First low |
| 15+n | n | Payload |
| n−1 | n+16 | Complement of payload |

With no message and a blank right tail the marker remains high forever.
The first low is a moving arrival detector. The processing time can
be counted from that event without knowing the distance. For a
payload of one sent at n = 6,144, the receiver waits across 12,286
zeros. Site 6,159 reads one on arrival and site 6,143 reads zero at
tick 6,160. The [Lean proof](../../../Rule30/TransitWestNand.lean) checks the
actual bits, verifies an idle return after 2,048 ticks and proves the
claim for every positive multiple.

## Why a finite program can wait

Call ordinary site j+t at tick t address j. Before the message arrives,
the high marker at address 14 makes everything to its left evolve
[exactly as in the idle run](../../../Rule30/TransitWestWait.lean). On contact
the marker becomes the NOR of the incoming pair. The next address
becomes the complement of the first input bit because the pair is
nonzero. These two facts hold at every distance n ≥ 2. The alignment
requirement concerns the waiting program.

For any finite gate list and any desired number of additional
readouts, let H be the last relative tick needed. A receiver occupying
addresses 15−2H through 14 returns on this interval after 2^(2H)
idle ticks. Its actual period can be much smaller. Any aligned arrival
therefore supplies the same program with a new operand. The
[finite receiver theorem](../../../Rule30/TransitWestMail.lean) covers every
such delay, both payloads and all suffixes. On blank right tails the
same launch, input and output also recur indefinitely at fixed
addresses moving right. A full return repeats the original input.

## Retaining a phase decision

In this mode the left background repeats 28 cells. Retain a
[carry register](../front/README.md) from its level-m address d to the
right. Its full period is T = 2^(m+1). The boundary bit H changes
polarity halfway through. Write B for the next bit.

The [visible trace](../../../Rule30/TransitWestPort.lean) consists of H and
H OR B at each tick. While these two signals agree, the entire
receiver to the left evolves identically for all candidates. Any two
different phases have [different histories](../../../Rule30/TransitWestPhase.lean)
before tick T/2. At the first difference sample H if it differs.
Otherwise both H values are zero and B differs, so sample B.

The [compiler](../../../Rule30/TransitWestProgram.lean) specifies the desired
receiver row at the sampling tick, then works backwards. Given two
adjacent old cells and the next output, Rule 30 determines the old cell
to their left by XOR. Synchronization of the fixed carrier bounds
the initial patch. The entire patch is the same for either source.
The source occupies its own right half-line and follows its unmodified
trajectory in the frame moving right.

[One output](../../../Rule30/TransitWestJudge.lean) at site 1−t reads zero for
the reference and one for the other phase at t = T+4k for all k ≥ 0.
The two outputs remain opposite at **every** intervening tick. At the
first full return and at every T+4Tk, the verdict and the original
source are simultaneously present. On every nonempty finite seed
there are [pairs agreeing on arbitrarily long initial intervals](../../../Rule30/TransitWestDeep.lean)
of the actual register. For example, phases 256 and 769 of the
level-nine register from a single live cell agree on 23 cells.
Only the OR first differs, at tick 12. The direct verdict starts
at tick 1,024.

## Processing the sample

The [gate library](../../../Rule30/TransitWestGates.lean) uses left-going
coordinates j, meaning physical site j−t relative to launch. The
accumulator is at 15. Two pulses place the other operand at 1 and
its complement at 3. Fourteen further pulses realize any of the 16
truth tables, leave the answer at 15 and clear all 14 workspace cells.
An independent two-pulse load can now supply the next operand.
The [machine invariant](../../../Rule30/TransitWestMachine.lean) includes
every unread command. Seven final pulses restore the carrier.

The [phase program](../../../Rule30/TransitWestProbe.lean) first normalizes
the sample by XOR with the reference bit. The programmed gates then
operate on that live decision. The output on coordinate 15 remains
readable every four ticks indefinitely. In the delayed-message mode
the clock starts at arrival and the finite receiver includes precisely
the cone needed for the chosen readout horizon.

The phase reader can require a different program for each pair.
The fixed receiver uses a formatted gap and aligned launch. Neither
construction shows a machine that chooses a new delay from previous
results and reads independently rewritten data on that schedule.
They do not establish universality.

## Verification

    make orbit_fast
    python3 -m research transit_west
    python3 -m unittest discover -s tests -p test_transit_west.py
    lake build Rule30.TransitWestNand

[Python](transit_west.py) builds the programs and checks native
evolution of the initial rows. The [tests](../../../tests/python/transit/test_transit_west.py)
include all 64 gate and operand combinations, both kinds of first
difference, and aligned arrivals. The optional
[Z3 search](../../../wip/reversible/west_gates.py) can rediscover the
instructions. Lean checks each chosen instruction in the kernel
independently of the search and native replays.
