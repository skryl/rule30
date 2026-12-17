# Lever, a single generated bit controls the comparison

[Lever.coupled](../../../Rule30/PentaLeverSignal.lean) connects a logical
cyclic tag head and a physical Rule 30 cell. There are two independent
binary fields of arbitrary length and two legal eight-command prefixes.
The prefixes differ at five positions. One ordinary tick produces two
rows that differ **only at one cell**, the first generated bit.

Watch sites −12 through 0 for `0010101101010` at every tick. On each
input the marker appears iff the cyclic tag run empties. No edit,
external release, moving reader or supplied clock is needed for this
alarm. In the diagnostic experiment, flip only the generated cell
at tick one. For every choice of both fields, the alarm now agrees
with the tag continuation obtained by flipping just that generated
head and leaving the phase and all other tape cells unchanged.

| First eight commands | Written packet | Physical branch | Tag run empties iff |
| --- | --- | --- | --- |
| `00110000` | `100` | Pulse scans the records | u has fewer ones than v |
| `01000101` | `000` | Carrier stays idle | Never |

On the entire strict-comparison region the one-cell edit switches
the verdict in either direction. On a tie or a reverse inequality,
even an enabled scan cannot make the detector fire.

**Scope.** This is a new input family for [Slant](../slant/README.md),
the two-rule source `(10,0)`. The prefix supplies one independent
choice. The scan physically compares the two fields, and the proof
reduces all later tag sweeps to the stated comparison and a residue
test. The input slots and periodic records share initial packets.
The dates for inspecting these records are external observations.
The one-cell intervention is at the **write**, not at its later
reread. A recurrent physical FIFO computing every generation and
a halt detector for universal programs remain open.

## Logical calculation

For u,v let n = |u|. The left field l starts with `11`, then
three copies of u followed by n ones per copy. The right field r
contains three copies of v followed by n+1 ones per copy. Each left
one encodes four commands `1100`, each right one encodes `0110`.
Every zero encodes `0000`. Prefix these frames by one of the two
eight-command words above.

After exactly 8 commands the output packet follows all unread input
frames. At command 8+4(|l|+|r|) it starts the generated tape. If
A and B are the counts in l and r, the complete tape is the displayed
packet followed by `(100)^A (010)^B`. The phase is zero for both
variants. The counts satisfy

    A+1 = 3 (count(u) + n + 1)
    B   = 3 (count(v) + n + 1).

For packet `100` the ordinary Slant band test applies to A+1 and B.
Here A+1 < 2B, so the only way to empty is A+1 < B.

For `000` the leading high has disappeared and the write phase
differs from the parity of the number of highs. This mismatch persists.
[Lever.thirds](../../../Rule30/PentaLeverThirds.lean) proves the general test.
With alternating runs of high phases of lengths a,b meeting at a
repeated digit, a run that starts high survives iff b ≡ a+1 modulo 3.
If it starts low, it survives iff b ≡ a+2 modulo 3. Both criteria
are invariant under rounded halving, and the final high in a
surviving run keeps rewriting `10`. In particular the
[second prefix](../../../Rule30/PentaLeverSource.lean) survives on arbitrary
l,r exactly for B ≡ A+1 modulo 3, which the encoding ensures.

## Physical calculation

Use N = 2+|l|+|r| and g = ⌈N/200⌉. The payload is g zeroes, l,
then the complement of r. Put M = g+|l|+|r|, k = |r|−1 and
J = 90+1140M. Use the ordinary [Balance](../../hidden_tile/balance/README.md)
board below J. Above and including J use the period-26 tile
`0x1ca53f4`, least significant bit first, with the first eight
commands placed in order at the following offsets from J.

    72  76  77  79  78  80  81  82

For `01000101` this leaves the carrier intact. For `00110000` the
changed sites are 76,77,79,80,82. The finite patch has
[604+29700M+5304k cells](../../../Rule30/PentaLeverCode.lean) between
periods 2 and 26. The timing stripe uses only k and M.

* At tick 1 the three output cells are J+83 through J+85.
  [Lever.collapse](../../../Rule30/PentaLeverCollapse.lean) proves that
  exchanging J+83 gives the entire other row. At every tick
  t ≡ 1 modulo 17 the same three bits reappear at J+82+t
  through J+84+t on an eastbound ray.
* [Lever.pulse](../../../Rule30/PentaLeverLaunch.lean) verifies that the
  active input launches the standard seam at ray J and tick 68.
  The other input leaves every data block idle indefinitely.
* For the remaining four-command frames, number the first one 2
  and increase up to N−1. Use the input and write times from Slant
  for that index. The three prefix bits reappear at 34N+1, after
  every frame write. Every generated frame appears in order after
  this reread. In both settings [Lever.west and Lever.east](../../../Rule30/PentaLeverSlots.lean)
  verify the displayed data against real cyclic tag appends,
  including the validity bit for omitted writes.
* For frame i write q = g+i−2 and let H count the high payload
  blocks before q. Its return date is 77+7140q+170H.
  [Lever.trigger](../../../Rule30/PentaLeverRead.lean) identifies this
  date as the first departure from the moving clock on the
  enabled branch. On the other branch no departure occurs.
* If the pulse is enabled and the total payload count h is below k,
  the [first alarm](../../../Rule30/PentaLeverFirst.lean) is at
  1224+7140M+1326h. In every other case the detector
  [stays silent forever](../../../Rule30/PentaLeverCompare.lean).

## Replay

```sh
lake build Rule30.PentaLeverCode
make hidden_tile_pin orbit_fast
python -m research penta_lever 0 0 1
python -m research penta_lever 1 0 1
python -m unittest discover -s tests -p test_penta_lever.py -v
```

The two commands differ only in their prefix selection. In both cases
the generated packet reaches the tag head at command 76. At tick 1
the editable physical site is 20693. For the first prefix the source
empties at command 160 and the detector first fires at tick 136374.
For the second prefix the source repeats a complete configuration
at command 153. Direct replay checks every detector tick through
139196 and finds no alarm. Editing just site 20693 at tick 1
exchanges the two detector outcomes.
