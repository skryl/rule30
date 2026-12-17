# Reading the complete Seam queue from a single row

[Seam](../seam/README.md) gives a stationary alarm for the first
issue of **11** on a restricted family of cyclic tag tapes. On the
very same orbits we can recover the **entire current queue and phase**
at every reached frame boundary, and at every complete ten-tick
return in the live tail. The reader needs a large enough window of
one row. It gets no input word, elapsed time, slot count or list of
earlier appends.

The alarm works whether anyone reads the queue or not. At a frame
boundary it is even possible to replace **all sites from 14 onward**
by arbitrary bits and obtain the same first alarm date or the same
perpetual silence. This can destroy the history used by the reader.
The phase needed for the next decision has already reached the station.

## The physical difference an extra write makes

Consider `w = 0110000011`. The two initial 01 pairs from free bits
have already generated two ordinary 0001 writes by tick 60. The next
optional slot is vacant. In a diagnostic copy clear site 1 at tick 65.
At tick 80, both rows have exactly the same unread frame bits `000011`.

| Run | Source command | Phase | Waiting behind the unread train |
|---|---:|---:|---|
| Ordinary | 56 | 0 | Two copies of 0001 |
| Edited | 58 | 2 | Three copies of 0001 |

The ordinary row issues 11 on source command 65 and misses the beat
at tick 181. The edited row goes on to circulate six copies of 0001
forever and never misses a beat.

For any nonnegative k, d, l, take `0 1^k 0^(2d+1) 1^(l+1)`. First
11 is at command `8k + 12d + 4l + 21`, simultaneous with the first
spatial 01 at tick `20k + 40d + 60`. The next beat goes low. For
each j from 0 through d independently, clear the high cell at site 1
at tick `20k + 40j + 25`. Each such experiment changes a vacancy into a
valid pair. The rows agree with the two source states in the table
above with k and k+1 waiting copies respectively, fifteen ticks after
the edit. All subsequent odd beats stay high on the edited run. Its
terminal queue has `k + l + 3` circulating copies.

Thus there are arbitrarily many separate one-cell ways of suppressing
a later report, and the delay from an edit to the suppressed 01 can
be `40(d−j)+35` ticks. The clocks and physical head stay at the same
sites. The ordinary run requires no edits.

## How to recover a queue

Choose an upper bound m on both the number of free frames and the
elapsed time divided by 20, rounded up. Use sites −20m−26 through
20m+7. The first and last statements below are the two roles of
the western and eastern halves.

1. The rightmost one sits at 7+s after s ticks. This gives the
   current time. At a normal boundary, site 2 carries the complement
   of half the phase.
2. Read the western rail starting at site 0 and moving left. If
   its digits are y, repeatedly replace digit i by
   `y[i+1] XOR (y[i] OR y[i-1])`, with zero just outside site 0.
   This inverts the stored command encoding, including the part
   that would be disrupted by a future alarm. It is an external
   decoding operation. At offset 4 of each frame read b. A low at
   offset 6 identifies the start of the terminal clock. Remove
   the compulsory final true frame to obtain the unread free inputs.
3. For every earlier slot i, read the single site **s − 20i − 4**.
   Its value is the original optional bit XOR a mask depending
   only on s and the already recovered earlier bits. At the original
   contact all later inputs are still west of site 0. A difference
   at 0 persists one site farther right every tick, while all sites
   beyond that ray agree. Thus no later input can affect this sample.
4. For a true bit, also check **s − 20i − 6** against the corresponding
   reference ray. A mismatch terminates this scan once the historical
   frames have been exhausted in the live regime. In that regime
   the history includes the compulsory true frame.
5. At a normal boundary, each unread true bit still supplies a pair
   01, and each unread bit supplies a compulsory 00. Append the
   final pair 01. The historical ones count exactly how many 0001
   copies are waiting behind this train. On a live return there
   are just those copies and phase 0.

The signal and the decoder have different jobs. Two measurements per
frame in the east suffice for this readout once the endpoint is
known. The first measured sites are at least 16 and 14, respectively.
All these samples can be erased without affecting the alarm. They
give a sparse physical record of the inputs to completed writes.
The old copies need no individual addresses at the station because
all their contents are identical. No claim is made that the station
itself scans the archive or feeds arbitrary old payloads back.

## Replay and proofs

```sh
python -m research forward_loom_seam_reader 0110000011
python -m research forward_loom_seam_reader 0110000011 --edit 3
python -m research forward_loom_seam 0110000011
python -m unittest test_forward_loom_seam_reader
```

[ForwardLoomSeamScope](../../../Rule30/ForwardLoomSeamScope.lean) imports all
results in `Rule30.ForwardLoom.Seam`. The Python test compares
single-row readouts against separate literal cyclic executions.

| Results | Content |
|---|---|
| `Prefix.ray`, `Prefix.catalogue`, `Prefix.unread` | Independent address of each past input and access to unread frames |
| `Prefix.before`, `Prefix.whole`, `Prefix.transit`, `Prefix.agreement` | Decoded transitions, skipped commands and agreement with the alarm |
| `continued`, `window` | All live returns and the sparse observation bound |
| `later_mark`, `substitute`, `stored`, `sustained`, `deferred` | Every delayed one-cell comparison |
| `beyond`, `Prefix.insensitive` | Exact independence of the alarm from the eastern archive |
