# A Bobbin controller that grows two operands and regenerates

One 17-residue word C runs for any chosen finite number n of
four-sweep rounds. Every round it produces **42 C 0**. The two
fresh digits on the left join the left operand. The fresh zero on
the right joins the right operand. That operand alternates two
noncommuting substitutions and more than doubles each round.
All three regions share one actual binary Bobbin trajectory.

This construction requires a finite reserve, which can consist
entirely of copies of C. Its proved size is exponential in n.
A perpetual supply, eventual exhaustion and a stationary Rule 30
alarm remain open for this construction.

## One round

Use [Bobbin FIFO](../fifo/README.md) residues, starting
at write position four. Install

    u  C  v  reserve
    C = 33413413402424013

The left word u may use any of 0,1,2,4. The right word v may use
0,1,4. The left operand and the start of C receive write positions
4,4,4,4 in order. The end of C exposes **4,3,4,3** to v. Those
are the [Fibonacci phases](../fibre/README.md), now
sustained by a four-sweep controller. Their order matters. A
single 1 becomes 0 after 4 then 3, and 4 after 3 then 4.

| Old digit | New left word | New right word |
| --- | --- | --- |
| 0 | 14 | 010 |
| 1 | 1 | 01 |
| 2 | 10 | outside the right alphabet |
| 4 | 112 | 0104 |

Finally append 42 to the new left word and prepend 0 to the new
right word. The same C lies between them again. The old right word
and all previously written children still undergo the substitutions.
After k rounds the right length is at least 2^k (length(v)+1) − 1.

## Closing the phase sequence

Each residue r is encoded independently by six X/Y records. Put
a single Y at index (r+3) mod 5 and X elsewhere. Append XXX and one
binary zero after the whole encoding. The first two sweeps install
the FIFO. Thus a copy of C occupies 510 raw bits.

The sufficient condition on a reserve is that it sends the 4n
incoming alternating phases to 4n copies of four. This condition
is independent of either operand. The action of any word on 4n
phase coordinates has order dividing 5^(4n). The working C does
the forward transformation. Consequently 5^(4n)−1 more copies
of C undo its effect at the far end. This is one fixed raw block
repeated, with no special instruction per step. The repeated stock
is a size bound. The replay also checks much smaller reserves of
16 and 59 residues for one and two rounds respectively.

## A causal test on actual generated data

The final high in C during its fourth sweep writes Y = 00100.
That Y begins at phase three. Its high reaches the front at
phase zero and actually writes P = 10000. At any chosen return
erase only that high in the generated binary tape and continue.
The clock and controller still work. After m further rounds the
edited trajectory has at least 2^m fewer highs. The continuations
can take different numbers of ordinary commands.

Import `Rule30.ForwardLoomBobbinSpoolFault`. The theorems
`Spool.raw`, `growing`, `Ready.stages`, `boundary`, `generated`
and `amplify` cover the raw installation, all rounds, all
intermediate FIFO states, the switch, both writes and the edit.

```sh
python -m unittest test_forward_loom_bobbin_spool
python -m research forward_loom_bobbin_spool 2
python -m research forward_loom_bobbin_spool 2 --erase 0
python -m research forward_loom_bobbin_spool 2 --left 0124 --right 401
python -m research forward_loom_bobbin_spool 1 --uniform
```

For empty operands and the short two-round reserve, the right
words are empty, 0 and 0010 at commands 4591, 6084 and 6624.
Erasing the first generated high gives just 0 at the second return.
The full repeated reserve for one round regenerates at command
874784. The script applies the five raw appendants at every sweep.
