# A NAND wire for generated queue heads

Four inputs to the same cyclic tag program give all four two-bit
generated heads. In each case a raw Rule 30 cell computes their NAND.
The same fixed detector reports exactly when the run generates an
`0110`, equivalently when the queue eventually empties.
[Result](../../../Rule30/CopperFuseResult.lean) proves this for every n ≥ 0.
The physical rows for each n agree except at two literal input sites.

## From the original tape to the two operands

Use [Flag](../flag/README.md)'s seven appendants
`(0000001, 000111, 1, ε, ε, 0, 110)` and write `Z = 0000001`.
Positions and commands start at zero. Set j = 74 + 7n, m = 18 + 7n
and K = j + m.

The [input](../../../Rule30/CopperFuseCode.lean) starts with 70 cells. For
b = 0 the highs are at 2, 5, 12, 19, 26, 33, 37, 43, 51, 54 and 62.
For b = 1 they are at 2, 6, 14 and 21. Next come n copies of
`1000000` and four zeros. The short input (a = 0) ends here.
The long one (a = 1) adds a high followed by m − 1 zeros.

| a b | First 0110 anywhere | Tape at K | Empty by |
| --- | --- | --- | --- |
| 0 0 | 63 | `000000100011110110 Z^n` | K + m + 65 |
| 0 1 | j + 3 | `0110 Z^(n+2)` | K + m + 2 |
| 1 0 | 63 | `100000100011110110 Z^n` | K + m + 184 |
| 1 1 | never | `1110 Z^(n+2)` | never |

At j the 18-bit record and n trailing Z words have already been
generated. On the short branch the machine consumes that record,
rewrites it with a low first bit, then copies each generated Z
around the queue. On the long branch it consumes the extension,
writing nothing. At K both leading symbols are generated data.
The marker lies 14 cells into the record on both b = 0 runs.
On the quiet branch the queue reaches a seven-command cycle
through `0001111` and continues writing forever.

## One contact time

The [time calculation](../../../Rule30/CopperFuseTime.lean) gives two odd
elapsed strobe counts e₀ and e₁ at command K. The extension adds
exactly 2^(K+1) to the initial age and to the final age, cancelling
out of the elapsed count. For either a, choose the stride for b
to be `128 g e[1−b]` ticks, with g the odd solution to
`1 + g e₀ e₁ ≡ 0 mod 2^(K+1301)`. After 128 setup ticks all four
commands K therefore meet at S = 128 (1 + g e₀ e₁).

The [physical encoding](../../../Rule30/CopperFuseEncode.lean) uses a fixed
period-533 western background and blank east. Site 31 − S carries
input[j] with a zero default, and site 29 − S carries input[5].
Every other cell is independent of both a and b.

* At S the rank K + 1 tap at site 31 reads a. The second contact
  at 29 reads the complement of b.
* At S + 2 site 29 contains NAND(a,b).
* At S + 74 the [527-cell detector](../../../Rule30/CopperFuseAlarm.lean)
  at −510 through 16 fires for the first time on the three active
  runs. This precedes the next queue command. The fourth run
  stays silent forever.

In separate diagnostic copies all 16 reassignments of the two
contacts give the expected response through tick S + 74. Changing
the first invalidates every parse with the old head. Raising just
the low NAND result on the quiet run also triggers the packet.
The ordinary runs use no edits.

## Limits and verification

The second contact carries an independent copy of an input bit.
Its value agrees with the complemented second generated symbol.
Only the first contact has been identified as a queue rank tap.
The simulation uses two stride choices and a single opportunity
scheduled from n. An unscheduled reader for arbitrary queue runs
remains open.

```sh
lake build Rule30.CopperFuseResult
python3 -m unittest discover -s tests -p test_copper_fuse.py
python3 -m research copper_fuse
```

The Python checks trace source commands, appends and elapsed
strobe counts. The Python and native Rule 30 replays start at
contact and cover the detector window and diagnostic responses.
The full installation, earlier silence and infinite quiet case
rely on the Lean proofs.
