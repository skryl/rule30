# Read every computed write from one row

Start two [Lamp](../east_lamp/README.md) records A and B and give the
[Stream](../east_lamp_stream/README.md) program a literal input d per slot.
The new operation computes

    Z = d XOR (A AND B).

The site on d's rightmost ray holds Z at a verified tick. The moving
eastern writer also puts Z into storage, advancing from (A,B) to (B,Z).
The next operation uses that Z, and the physical pin and lamp deliver
Z two slots later. A single edit at the admission pin changes both
copies of Z in a separate comparison orbit.

The [moving reader](../east_lamp_reader/README.md) observes this outgoing
answer directly using a fixed local test on every tick. A second
schedule exposes both a literal control bit and the unmasked answer.

After any finite number n of writes, **n+2 cells on one row suffice
to recover all n generated answers**, at any chosen tick. The decoder
knows the time, delay schedule and fixed eastern background. It does
not need the two startup bits, any payload, or any earlier measurement.
The result holds on a finite patch between blank backgrounds, with all
bits evolving by ordinary Rule 30. Every desired sequence of n answers
has such a patch.

The sparse readout is passive. Two records feed further active writes.
The number of archived answers has no such bound, but the advancing
writer cannot yet read an arbitrarily old archive entry. The reader
can also predict answers before their emission by the same algorithm.

## A five-write example

For startup 11 and literal input 01011 the scheduled inputs are PpPpQ.
P and Q set the input pin low and high. Lowercase p and q cancel a
negative sign imposed by the earlier commands, as in Stream. Every
slot uses the same control for all four choices of startup bits.

| Slot | Incoming pair | Literal input | Answer | Next pair |
|---|---|---|---|---|
| 0 | 11 | 0 | 1 | 11 |
| 1 | 11 | 1 | 0 | 10 |
| 2 | 10 | 0 | 0 | 00 |
| 3 | 00 | 1 | 1 | 01 |
| 4 | 01 | 1 | 1 | 11 |

The lamps read 1110011. At tick 55,076 take the seven samples below.
Their raw values are 0000101. They decode to the initial pair 11 and
the five literal inputs, yielding answers 10011.

| Role | Site at tick 0 | Site at tick 55,076 | Sample |
|---|---:|---:|---|
| B | 219 | 55,295 | 0 |
| A | 209 | 55,285 | 0 |
| Input 0 | −10,546 | 44,530 | 0 |
| Input 1 | −23,086 | 31,990 | 0 |
| Input 2 | −35,626 | 19,450 | 1 |
| Input 3 | −48,166 | 6,910 | 0 |
| Input 4 | −60,706 | −5,630 | 1 |

## The two paths

For slot j, let K be the [admission block](../east_lamp_stream/README.md)
and r = −1 − 57K. Its input pin at tick 39K is on site r + 39K.
The arrival equals d XOR F, with F fixed by the previous commands.
At tick T = 39K + 32 + F the ordinary cell on site r + T equals Z.
For the first slot it is on site −3,299 at tick 7,247.

The eastern write port also carries Z. In slot zero this is tick
10,452 and site −4,319. Storage confirms the value at tick 11,505,
the other pin returns B, and the next pin and lamp return Z at ticks
20,670 and 20,756. Both paths react to replacing the receiving pin
by V XOR F. The proof concerns this shared cause. An edit of the
outgoing ray at tick T has no proved effect on the active writer.

## Why the samples suffice

A rightmost difference advances one cell east per tick. At a known
initial site r, compare the observed sample at r + t with the evolution
of a baseline having zero at r and identical cells strictly to the east.
Their XOR is the initial value at r. Starting with B and A and continuing
in payload order, the decoder can construct each baseline from the
preceding answers. The remaining west is irrelevant. The decoder does
simulate baseline orbits, so a small sample count need not imply a fast
read. The replay constructs one trial strip per bit and reuses its
eastern suffix for the corresponding baseline. Any first j+1 computed answers can be recovered using just the two
startup cells and the first j+1 further samples.

For an arbitrary desired output sequence, put the two startup values in
front and XOR each desired bit with the product of its two predecessors.
These are valid literal inputs giving exactly the requested outputs.
For a finite sequence ending at index n−1, truncate the west before the
source of slot n+1. With a blank east, the whole initial support lies
between that source and site +697. All required active returns and all
later sparse readings are preserved.

## A separate edit of the archive

The archived value can also be changed without updating the moving
packet. On a second run with startup 11 and payload 010, replace
one bit at tick 28,665, site −6,961. This is the newest ray when
the third active pair has been stored. At tick 62,996 the sparse
reader recovers the alternate payload 011 and the lamp history 11101,
while the active writer continues with its original data and history
11100. The replay verifies every full register and front lamp across
the next four slots.

The proof extends to every slot and every future read time. After
toggling the newest ray, exactly the last archived answer so far
changes. The live invariant still holds for all future commands.
More generally an alternate eastern suffix can hold any compatible
archive without changing the active register. These comparisons test
where the data is stored. The ordinary circuit makes no edits.

## Exact capacity at the current interface

Fix the unread instructions and waits at a slot boundary. Compare
any two rows satisfying the live register conditions there. They
have identical future sequences of front pins, stored bits, lamps,
write ports and readbacks exactly when their two current records
agree. Consequently **at most four** future observation sequences
are possible for the same remaining program. All four initial pairs
can be set independently. The limit applies even with arbitrary
eastern archives. It concerns this particular restored interface.
A larger active store would require a different invariant or a
different way for earlier data to affect the unread instructions.

## Verification

[Archive](../../../Rule30/DrumEastLampStreamArchive.lean) proves `generated`,
`activeReturn` and the physical pin replacement `replace`.
[Read](../../../Rule30/DrumEastLampStreamRead.lean) proves `simultaneous`,
`sparse`, `realizes`, `support`, `finite`, `untouched`, `permanent` and
`separation`, `equivalent` and `capacity` in
`Rule30.DrumEast.Lamp.Stream.Archive`.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_archive 01011
python -m research drum_east_lamp_archive 010 --edit
python -m research drum_east_lamp_archive 011 --pair 10 --tick 45017 --waits 1 0 2
python -m research drum_east_lamp --program PpQ --pin 0
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
lake build Rule30.DrumEastLampStreamRead
```
