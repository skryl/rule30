# Autonomous command delivery and a stationary count comparison

Each binary word installs a finite Rule 30 row between the same two
periodic tails. The ordinary orbit generates all the commands and
their vetoes from the [Rotor experiment](../seven_rotor/README.md).
There are no changes to the row after installation. The detector
checks for **01 at sites 0 and 1 at every tick**, including tick zero.

Let m be the word length, S its number of ones and 0 ≤ K ≤ m+1.
Set N = 170(m+1)+3. The left side of the row depends only on m, K
and a selector. The right side depends only on the word.

| Selector | Alarm condition |
|---|---|
| 0 | S > K |
| 2 | S ≥ K |
| 4 | S ≠ K |
| 6 | always |

When S > K the first alarm occurs at 70N−84S. Other positive
outcomes first report at 70N+36−84K. All negatives stay silent
forever. For example, gate 4 with K = 1 reports on 00 and 11 and
stays silent on 01 and 10. The same construction works for any
finite length and the same right side supports every comparison.

## A trace in both machines

The first command is at tick 140 and site 15(N−4)+18. Each next
command moves 30 sites left. A generated pair appears 55 ticks
after each command and 17 sites to its left. Its second cell is
the veto.

| Input bit | Command cell | Generated pair | Next delay | Active source phases |
|---|---|---|---:|---|
| 0 | 1 | 01 | 140 | 42, 390 |
| 1 | 0 | 00 | 56 | 27, 375 |

The [fixed cyclic tag scanner](../seven_anchor/README.md)
executes those two active one-head instructions for every bit,
in order, after consuming the original tape and before any marked
instruction. Both choices are ordinary executions of the same
cyclic program. Its marked event occurs exactly for a positive
outcome. On every negative input the source remains live forever.

## What the encoder does

Start with the bare period-15 ether. The inverse rule derives the
left cell of a predecessor triple from the prescribed next bit and
the other two predecessor cells. A check over seven time phases,
15 residues and four boundary pairs proves that 18 consecutive
ambient target bits restore the ambient predecessor pair. Hence a
finite patch with support in (l,u] has a predecessor with support
in (l−18,u−1]. This is `Torch.Outside.inverse`.

Start with r = 168(m+1)+3. Read the word backwards and include an
extra zero for startup. For each bit apply the following operation
to the entire current packet on the bare ether.

1. Take 56 predecessor steps for a one or 140 for a zero. Use
   15r−12 as the initial right bound, decreasing it at each step.
2. For a one flip site 15r+18.
3. Increase r by two.

Finally install the low-bit-first 38-bit word `0x77c657c1` at
15N+1. Beyond 15N+38 the right side is ambient. The left drive
uses t = 70N−5−84K ticks of the ordinary period-seven drive,
41 selector bits and a zero, with an alternating tail beyond
6(t+42) cells. Thus the total installed width is linear in m.

The inverse encoding uses the bit-dependent transit durations.
It does not compare S with K. In the forward proof the preceding
command is processed while the remaining packet evolves back to
its next launch state. Separation of these disturbances keeps
each veto intact. The resulting comparison uses their accumulated
travel time. This realizes a fixed scanner with an encoded finite
command word. It leaves open control by arbitrary cyclic tag runs
and a supply of independent commands beyond those encoded.

## Replay and verification

```sh
python -m research compass_bell_aperture_seven_torch 101 --k 2 --gate 4
python -m research compass_bell_aperture_seven_torch 111 --k 2 --gate 4
python -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_torch.py'
```

The replay samples command and veto cells on the unedited physical
orbit, maps those samples to source phases and checks the stationary
detector over a finite horizon. The phase list in this replay comes
from the physical samples. The full cyclic tag trace guarantee and
all permanent negative results are proved by `Torch.joint` in
`CompassBellApertureSevenTorchControl.lean`. The theorem
`Torch.different` specializes this to the inequality test.
