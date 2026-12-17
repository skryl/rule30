# A stored target becomes the next operand

Each record supplies two independently chosen bits, a control `b` and
an old target `d`. Given an incoming operand `x`, Rule 30 writes

```text
z = d XOR (x AND b)
```

to the moving target. Eighteen ticks later, that very result becomes
the operand of the next record. Any finite list of these updates can
precede the [ordinary infinite command reader](../packet_diagonal/README.md).
The initial row can use the same two fixed periodic backgrounds for
all finite inputs.

Two separate site tests establish the causal connection.

* Change `d` in the program **before starting**. One tick before that
  record writes, the two entire physical rows differ at exactly the
  target site. Every other site agrees.
* In a separate trial, override just the newly written site with a bit
  `z'`. The next operand becomes `z'`, and the remaining gates
  continue from it. When every remaining control is 1, the change
  persists through any remaining targets and offsets every subsequent
  boundary of the fixed alternating program by four digits.

The unmodified run uses no interventions. The primary Lean results
are `stage_orbit`, `initial_replacement`, `result_replacement`,
`Stage.before`, `Stage.after` and `Stage.persistent` in namespace
`Rule30.Diagonal.Packets`. Import `Rule30.PacketTargetLast`.

## Reproduce a chain

```sh
python -m research packet_target 10110110 --initial 1
python -m research packet_target 10110110 --initial 1 --change 1 before 0
python -m research packet_target 10110110 --initial 1 --change 1 after 1
python -m unittest discover -s tests -p test_packet_target.py
```

The input is a string of `bd` pairs, read left to right. Stage numbers
start at zero. The ordinary example has four records.

| Stage | Start tick | Operand site | x | b | d | Written | Next operand |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2 | −2 | 1 | 1 | 0 | 1 | 1 |
| 1 | 332 | −154 | 1 | 1 | 1 | 0 | 0 |
| 2 | 662 | −306 | 0 | 0 | 1 | 1 | 1 |
| 3 | 992 | −458 | 1 | 1 | 0 | 1 | 1 |

For stage `k`, write `t=2+330k` and `j=−2−152k`.

| Tick | Physical site | Observable |
|---:|---:|---|
| t | j | Incoming operand x |
| t + 70 | j − 71 | Complement of b |
| t + 228 | j − 228 | Old target d |
| t + 311 | j − 145 | Old target d, one tick before the update |
| t + 312 | j − 144 | New target z |
| t + 330 | j − 152 | Next operand z |

The three target observations have the same site minus tick, so they
refer to the same right-moving ray. The result then travels eight
sites left in 18 ticks. The replay works directly with the Rule 30
update in moving coordinates, with the right exterior blank and
enough of the actual left prefix to cover every observed ray.

## The finite relay

One diagonal digit holds two physical bits, high bit first. A record
uses 228 digits for the NAND command and 13 more for a transfer.
The first part takes 84 scans. To see how it treats an arbitrary
suffix, label the three permutations of a scan by 0, 1 and 2 in
the order reflection, addition and complement. The 84 incoming
keys of the suffix, listed in chronological order, are

```text
121202002120   repeated seven times
```

with just the final 0 changed to 2 if `x AND b` holds. This is proved
for every active prefix and every continuation by `Frame.profile`
and `Window.transport`.

At scan 83 the target pair is `(1,d)`, and the twelve following
digits are `331223233022`. In the next scan the final key determines
the Toffoli update. The high bit can also change. All four pairs are
allowed. Reading the twelve digits with the new pair as incoming
carry produces one of these 13-digit words.

| New digit | Transfer word | Next operand |
|---:|---|---:|
| 0 | 0103130201131 | 0 |
| 1 | 1012130201131 | 1 |
| 2 | 2012130201131 | 0 |
| 3 | 3012130201131 | 1 |

The following five scans emit the keys `20200` for a 1 and `20202`
for a 0. They restore the two-carry test for the next active prefix.
Theorem `Linked.transfer` checks every admissible incoming carry,
including the cases caused by changing the written low bit.

The encoder places commands and targets from the end of the list
backward. It uses the inverse of two **fixed** scan sequences, the
84-key schedule ending in 0 and the five-key schedule `20200`.
No intermediate operand or gate result is needed to construct the
program. The initial operand is supplied at the first marker only.

## Fixed backgrounds

After the finite list, use any finite sequence of ordinary commands
and then repeat the negation command forever. Append at most 227
identity records `(1,0)` before that continuation to align the phase.
The 456-periodic background on the left is the same for all programs.
The right exterior is blank.

A four-cell pattern `0010` occurs within each period in every phase
of the left background. Inverting one Rule 30 step from the right
at that pattern fixes two source bits regardless of the incoming
pair. The rest of the leftward inversion agrees with the background.
Iterating gives the explicit linear patch bound in `bound` and
`fixed_background`. The shorter replay uses unpadded lists since
it observes only a finite prefix of the orbit.

A longer target program still takes a longer initial patch. Each
record uses a fresh target. The next stage consumes its newly written
value as an operand, while the sequence of future command addresses
is fixed in advance. Reusing unbounded storage as a program remains open.
