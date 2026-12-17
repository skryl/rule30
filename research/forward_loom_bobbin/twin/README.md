# Independent bits on a growing Bobbin tape

The same five cyclic tag rules preserve an arbitrary finite array
of bits through **infinitely many complete rewrites**. Every bit
selects three actual writes per cycle. The tape gains five symbols
per stored bit per cycle. No control string is added after initialization.

For example, store `01`. At source commands 67 and 77, the two
generated bits select an empty append and `01000`, respectively.
Those choices return at commands 152 and 167, then at 267 and 287.
The gap between neighboring bits grows by five commands each cycle.
All the source command numbers are independent of the stored data.

[The physical theorem](../../../Rule30/ForwardLoomBobbinTwinRead.lean)
uses the existing [moving Queue](../../compass_queue/overview/README.md) on an ordinary
Rule 30 orbit. A single physical bit reads each decision. An external
reader still authenticates the moving command openings. The command
numbers below are **source steps**, not ordinary Rule 30 ticks.

## Three sweeps per cycle

Bobbin uses the appendants `10000, 00100, 01000, 0, 00110`.
Call the four five-bit words P, Y, X and Z, respectively. Encode
zero as XY and one as YX. Append four zeros once to the whole input.
Each row below is the exact tape per bit at a generation boundary.
Concatenate rows in input order. There are no separators or trailing
zeros after the initial sweep.

| Sweep in cycle m | Stored zero | Stored one | Test offset within the selected record | Appended on one |
| --- | --- | --- | ---: | --- |
| 0 | Yᵐ Y X | Yᵐ X Y | 1 | P |
| 1 | Yᵐ Y P | Yᵐ P Y | 0 | Z |
| 2 | Yᵐ Y Z | Yᵐ Z Y | 3 | X |

The selected record is the one immediately after Yᵐ. At the
specified offset its bit equals the stored bit. Zero appends nothing
on that command. Other commands are executed normally, including
the writes required to reproduce the padding. This is the
[complementary-pair specialization](../../../Rule30/ForwardLoomBobbinTwin.lean)
of [Bobbin growth](../fifo/README.md).

Each sweep starts at instruction 4. X appends P, P appends Z,
and Y appends Y. The first three bits of Z and Y agree. At the
fourth bit Z writes X as well, while Y makes no second write.
Thus each Z contributes YX to the next sweep and each Y contributes
only Y. That extra X preserves the orientation of the stored bit after
the pair grows. The next cycle reads that generated choice again.

## Locate the write

Let n be the number of input bits, i a zero-based bit index, j the
sweep 0, 1 or 2, and m the zero-based cycle. The first cycle starts
at command 10n + 4. Let D be the current cycle start and W = 5(m+2).
One sweep has nW commands. Increase D by 3nW to start the next cycle.
Within this cycle the [decision command](../../../Rule30/ForwardLoomBobbinTwinSlot.lean) is

    k = D + (nj + i)W + 5m + offset[j]

The theorem `Twin.recurrent` verifies all three writes and the
return to the first kind of write. `Twin.independent` holds for
arbitrary words on either side of a chosen bit and beyond any
requested command. `Twin.growing` proves the exact increase in
binary tape length. The number of independent bits is fixed by
the initial input. The new padding adds distance, with no extra
independent information assumed.

At the moving reader's opening tick s for command k, put r = 3k.
[Return.sample](../../../Rule30/ForwardLoomBobbinReturnTap.lean) reads
tap r+1 at tick s plus three times 2ʳ strobes. The laboratory site
is the tick plus the moving tap coordinate. The entire queue after
the command is proved to be its previous tail followed by the
prescribed appendant exactly when the sample was high. This gives
one unedited execution per input with the fixed five-rule header
and zero exteriors. It does not supply an autonomous stationary
alarm, a universal tag compiler or a proof of universality.

## A separate programmable delay

There is a second way to make any chosen data word feed later
writes. Use the [depth substitution](../depth/README.md)
on an arbitrary string of digits 0 and 3. Apply H any positive
number d of times, then translate each 0 to P and each 3 to
`00010`. Each generation removes exactly one level. After each
return the actual binary spelling of a surviving 0 is P and that
of a 3 is `00010` followed by five zeros. This includes all padding
bits, so one can recover the full tape as well as its residues.

[Return.written](../../../Rule30/ForwardLoomBobbinReturn.lean) proves every
level. `Return.data` reads the regenerated first bit at the start
of any record after d generations. A 0 record starts with one
and immediately writes P. A 3 record starts with zero and does
not append on that command. This construction uses input space
exponential in the requested depth.

## Replay

```sh
python3 -m research forward_loom_bobbin_twin 01 --cycles 3
python3 -m research forward_loom_bobbin_twin 101 --levels 3
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_twin.py
lake build Rule30.ForwardLoomBobbinTwinRead
```

The replay runs the literal five-rule binary program, compares the
whole queue with the predicted words, checks each scheduled append
and independently verifies the five-residue FIFO at every boundary.
The moving Rule 30 tap correspondence is checked in Lean.
