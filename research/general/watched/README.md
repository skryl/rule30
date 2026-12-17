# A growing word with a continuously enabled stop test

Watch **01 at sites 0 and 1** on every physical tick. The initial row
stores the input directly, with the same seven-site left background
and zero right background for every input. The controller has no
deadline. Every four ticks it checks the current first digit and rewrites
the full word, adding a digit at the other end. A match gives the first
alarm. If no match ever occurs, the detector stays silent forever.

[WatchedTable.lean](../../../Rule30/WatchedTable.lean) gives the word machine
and its exact simulation. Its rewrite rule is a single fixed table of
permutations. A [uniform bound on the first hit](../../watch/deadline/README.md)
now rules out universal halting with this stop test.

## Replays

    python3 -m research watched
    python3 -m research watched --flip 28 47
    python3 -m research watched --switch 1 --trace
    python3 -m research watched --switch 0
    python3 -m research watched --gate 7 1 1
    python3 -m research watched 0x52 --passes 250

The first two examples start with 0x71a09. The first gives a report at
tick 240. The second is a separate diagnostic with one bit flipped at
tick 28, on a newly occupied site. That execution enters a region proved
silent forever. The replay simulates the whole detector cone at every
tick and independently applies the permutation table. The limit only
controls how much of the orbit to display. The script distinguishes
verified permanent silence from a finite simulation with no hit so far.

## The word machine

Read the word starting with its least significant hexadecimal digit.
Zeros beyond the end are implicit. For example, 0x71a09 starts
with 9, 0, 10, 1, 7. Use the following operation at every digit
simultaneously, with a fixed neighbor 3 immediately before digit zero.

1. Read the digit d and its right neighbor r. Look up their permutation
   number in the 16-by-16 table.
2. Apply that permutation to the left neighbor. Store the result here.
3. Report if the **old** digit zero was 4, 8 or 12.

There are 35 permutations of the sixteen digits. They appear in
`CHOOSE` and `CONTROL` in [watched.py](watched.py), low entries first,
and identically in `Table.choose` and `Table.control` in Lean. The
select table stores bytes, and each permutation stores four-bit entries.
`Table.recover` checks the inverse of every selection. When d and r are
zero, the permutation is the identity. Thus each step extends any
nonzero word by one digit and copies the old final nonzero digit there
(`Table.extends_right`). Starting at the right end, each preceding old
digit can be recovered from the new digit and two already recovered old
digits. The comparison result is unnecessary for this inverse.

## Initial row and readout

Repeat `0010011` through site zero on the left. Site zero has residue
zero modulo seven. Site 1 is zero. Load digit i in low-bit-first order
at sites 2+4i through 5+4i, with zeros in unused positions. A finite bit
list can use a final 1 when trailing zeros must remain distinguishable.
The left and right periods are fixed regardless of length and data.

Until a first match, site 0 reads `0111` repeatedly. At the beginning
of a pass site 1 is zero. If the old bits at sites 2 through 5 are
A, B, C, D, then site 1 four ticks later is

    NOT (A OR B) AND (C OR D).

This is exactly the test on the first digit. The three intervening
ticks cannot report because site 0 is high. Site 0 is low again four
ticks after starting. On a miss the **entire physical row** at this
instant is the original encoding of the new word. No configuration is
restored externally. On a hit the pair 01 is already visible.

The table follows from packing twelve consecutive sites. Their middle
four outputs after four ticks are independent of the exterior. For
digit zero the left group consists of sites −2 through 1, namely 1100
in physical order, giving the boundary digit 3. The kernel checks every
one of the 4096 neighborhoods. `Table.sample` identifies all digits on
the same row at every live pass. `Table.machine` is a concrete
`Rule30.Simulation` and `Table.correct` proves eventual alarm if and
only if the digit machine reaches its stop test. For the first match
at word index n, counting the input as zero, `first_iff` gives the
first alarm at tick 4(n+1).

## A signal goes out and comes back

Use the two inputs 0x882a2 and 0x88aa2. Their only difference is at
site 13. Both have their last nonzero site at 21. Some checkpoints are

| Tick | What changes between the two ordinary runs |
| ---: | --- |
| 0 | Only site 13, carrying the input bit |
| 20 | Only site 33, carrying that same bit |
| 56 | Site 13 now carries the complement |
| 72 | Sites 2 through 5 are 1010 or 1011 in physical order |
| 108 | Only the second input produces its first report |

At tick 20 the complete infinite rows agree everywhere except site 33.
This site lies twelve positions beyond the initial patch. Its value
therefore determines the later choice between firing and permanent
silence. The first input enters the proved silent set at tick 72.
`Switch.carried`, `returns`, `compare`, `reports` and `suspended`
verify this example. Neither ordinary run uses an edit.

## A repeated sequence with an exit

For 0x71a09 the following low bytes occupy sites 2 through 9 at
successive multiples of four ticks, including tick zero.

    09 99 19 99 19 99 19 99 99 19 59 ed 8a 01 a2
    09 99 19 99 19 99 19 99 99 19 59 ed 8a 01 a2
    09 99 19 99 19 99 19 99 99 19 59 ad ca 41 d2
    b5 32 35 d2 b5 b2 5d fa 61 ea 61 3a 91 a7 5c

Two identical fifteen-pass stretches are followed by eleven more
matching bytes. The lowest digit is C at word index 59. The first alarm
is at tick 240. The finite word continues to grow throughout.

The initial last 1 is at site 20. At tick 28 the two rightmost bits
are 11 at sites 47 and 48. In the diagnostic execution, flip site 47
only. The displayed low bytes still agree through index 30. They first
differ at index 31, and the altered execution enters the silent set
at tick 140. `Episodes.loops`, `distant`, `before_exit`, `firing` and
`off` establish these claims. The repeated byte sequence is specific
to this example.

## Programmable decisions and permanent suspension

The first 52 bits can hold one of sixteen gate layouts. The two inputs
are individual cells at sites 16 and 17. Bit a+2b of the supplied
opcode specifies the answer. All higher data are unrestricted. A
positive result produces the first alarm exactly 52 ticks later. A
negative result enters the silent set within 20 ticks. The same
guarantee applies if a gate layout is reached in a running word.
See `Gates.sites`, `apart`, `hit`, `sleep` and `launch`.

The silent set uses just thirty twelve-bit prefixes. All words starting
with low byte 0x52 are included. The kernel tests every prefix with all
sixteen possible incoming digits. The low digit alternates between
2 and 5. The controller continues checking it and rewriting the
unbounded word. Site 2 toggles each pass. In a diagnostic copy flip
site 2 at the start of a pass. When the original bit was 0 the next
write to that site changes. When the original bit was 1 the alarm
comes on four ticks later. `Locked.stable`, `Locked.silent`, `reuse`
and `alternation` prove these properties at every visit.

## Limits

The word can grow indefinitely. For this left half and this detector,
[Lean proves](../../../Rule30/WatchBound.lean) that the first hit must occur
before $4\cdot123^{87}$ ticks if it occurs at all. The bound works for
every right half. The [decision procedure](../../watch/deadline/watch_deadline.py) can
often certify silence after only a few passes. A universality proof
would need a different observation or initialization.

Build `Rule30.WatchedTable` to check all the proofs. The lower-level
integer model, time and memory claims are in
[Watched](../../../Rule30/Watched.lean), [WatchedPass](../../../Rule30/WatchedPass.lean),
[WatchedMemory](../../../Rule30/WatchedMemory.lean) and
[WatchedEncoding](../../../Rule30/WatchedEncoding.lean). The remaining files are
[WatchedSafe](../../../Rule30/WatchedSafe.lean), [WatchedGates](../../../Rule30/WatchedGates.lean),
[WatchedSwitch](../../../Rule30/WatchedSwitch.lean), [WatchedLoop](../../../Rule30/WatchedLoop.lean)
and [WatchedEpisodes](../../../Rule30/WatchedEpisodes.lean).
