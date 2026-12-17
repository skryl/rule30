# Three commands selected by two changing operands

On the [original five](../../forward_loom_bobbin/fifo/README.md), a phase-three high
appends one low. A phase-three low appends nothing. In this array
two such decisions steer the **same subsequent high** into one of
three possible commands on the next sweep.

| Current high, low | Phase of arriving high | It appends | Next high, low |
|---|---:|---|---|
| 00 | 2 | X = `01000` | 01 |
| 01 | 3 | `0` | 10 |
| 10 | 3 | `0` | 11 |
| 11 | 4 | Z = `00110` | 00 |

The unedited [physical array](../../../Rule30/BobbinShuntCycle.lean) visits
every row in every four consecutive sweeps. This holds for every
register in every finite array. Every generated low and high operand
is an actual queue command. The high operand is the XOR of the previous
operands. The low operand is the complement of the previous low.

[Shunt.physicalAlarm](../../../Rule30/BobbinShuntResult.lean) uses the
[Weft](../weft/README.md) installation. Its accepting branch returns X,
consumes it, exhausts the queue and then gives a fixed 01 at sites
0 and 1. On the rejecting branch the alarm remains silent.
[Shunt.beyond](../../../Rule30/BobbinShuntResult.lean) finds all four cases
in four consecutive sweeps arbitrarily far beyond the physical alarm budget.

## Packet trace

Use the plates and pulses of [Gear](../../forward_loom_bobbin/gear/README.md).
Each [initial register](../../../Rule30/BobbinShunt.lean) occupies 45520 bits.
The original high bit enables 2030 X pulses, or 2030 Y pulses at
a later site if clear. The original low bit independently enables
2 Y, 45 X and 433 Y pulses, or 480 later Y pulses if clear. Vacant
slots start as five zeros. Every bit in the register is a constant,
a literal or its complement.

There are two complete four-plate drums per register. One shared
three-plate trailer follows all registers. After the first sweep
each register has exactly 32970 bits. Generated sweep n has stage
i = (n+1) mod 4. Index the raw queue from zero within each register.

| i | Starting phase | Trailer length | Low L | High H |
|---|---:|---:|---:|---:|
| 0 | 0 | 7659 | 808 | 18533 |
| 1 | 4 | 7698 | 754 | 18534 |
| 2 | 2 | 7673 | 686 | 18501 |
| 3 | 0 | 7600 | 708 | 18463 |

The [producer table](../../../Rule30/BobbinShuntCard.lean) gives positions
K and M with L < K < H < M. Both producers have high heads.
Write L′ and H′ for the next sweep's sites. For current operands
(a,b) the first high emitted by K reaches L′+b. The sole high
emitted by M reaches H′−1+a+b. It has a low on both sides, even
if its left neighbor was emitted by an earlier command.
[Shunt.relay](../../../Rule30/BobbinShuntRoute.lean) follows this exact
packet in the queue before and after emission and through delivery.
At the three positions H′−1, H′ and H′+1 the phases are 2, 3 and 4.
The command at H′ has a high exactly for a+b = 1.

There are three distinct statements about changing the input.

* **Unedited runs.** One external bit can load 01 or 10. On sweeps
  4n+3 the resulting operands are 00 or 01 respectively. In both
  runs the high operand is low and the same index 18577 writes X.
  Its high reaches index 18533 or 18534 in the next register image.
  [Shunt.paired](../../../Rule30/BobbinShuntSplit.lean) proves the observed X
  versus single-low reply and a rightmost difference on Rule 30
  rays at both the original low and the next high. These are equal
  logical command indices. The physical clocks can differ.
* **All four substitutions.** For any given page, keep both producers
  in place and change only its two operand bits, independently.
  [Shunt.variations](../../../Rule30/BobbinShuntReply.lean) proves the table
  for every source continuation. The width of the following queue
  changes by the difference in operand sums. The phase at the end
  of that queue changes exactly when the sums differ
  ([Shunt.bend](../../../Rule30/BobbinShuntBend.lean)).
* **One bit with arbitrary fan-out.** Flip just the low operand on
  one generated page. Every later register with matching initial
  low bit sees its own current operands unchanged and **both next
  bits inverted**. Any number of other registers can intervene.
  [Shunt.broadcast](../../../Rule30/BobbinShuntBlast.lean) proves this
  simultaneously for the same edited tape, via the later registers'
  own producers.

The substitutions are source tests. There is no claim that a
single physical bit edit installs one, or that the modified page
returns to the four-stage orbit. On the unmodified family all
registers increment independently. The whole generated source
configuration repeats after four sweeps, taking
4 × 32970 × (register count) + 30630 commands. Its earlier guard
has a finite decision deadline. A universal unbounded controller
and a later connection to the stationary alarm remain open.

## Replay

```sh
python -m research bobbin_shunt 01 --sweep 3 --steps 1
python -m research bobbin_shunt 10 --sweep 3 --steps 1
python -m research bobbin_shunt 00011000 --steps 1 --replace 01
python -m research bobbin_shunt 00 --control 10
python -m unittest discover -s tests -p 'test_bobbin_shunt.py'
```

The Python replay starts at the actual generated [precursor](../weft/bobbin_weft.py).
It executes one pop and the specified optional append per command,
including each complete intervening sweep. The third command flips
one low operand on the first generated sweep. The fourth exercises
the exhaust branch. The physical controller is replayed separately.
The moving clock, installation and stationary alarm are proved in Lean.
