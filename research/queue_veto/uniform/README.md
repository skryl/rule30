# A common clock and schedule for every label of a given length

The [parity sender](../front/README.md) now has an installer that
uses **only the input bits and the width**. It never runs the source,
computes its initial tape age, evaluates the input gates forward or
looks for a head tap. For equal lengths the initial patch boundaries,
clock origin, gate positions, contact date and potential first report
are identical. The exteriors are the 533-cell Canal and blank east.

At the first write of any input, the two unedited orbits for labels
differing in that bit agree **everywhere except the write cell**.
A diagnostic flip at this point exchanges the entire future with
the other orbit. On a clean run no changes are made. A stationary
**01** at sites 0 and 1 and a broken 13-tick rhythm at site 0 each
detect exactly the labels whose source tape eventually empties.

This is still the decidable parity family with a fixed opportunity
for a report. A physical XOR chain and a moving Binary queue run on
the same line. The proof gives no general way for a queue to trigger
that chain at an unknown command.

## Installer

Write the label as b followed by n further bits. Normalize the empty
label to a single zero. Put K = 14n + 12, M = 16n + 16, A = 2^M,
Q = 2^(K+1) and G = 9n + 10. The timing is

| Event | Rule 30 tick |
| --- | --- |
| First selector | B = 7A − Q − G |
| XOR release | 7A − Q |
| Transmitter contact | T = 15A − Q |
| First **01** on a halting input | T + 72 + 129·18A |

[UniformInverse](../../../Rule30/QueueVetoUniformInverse.lean) and
[UniformDrive](../../../Rule30/QueueVetoUniformDrive.lean) give an explicit
synthesis using backward updates. In right-moving coordinates the
rule is xᵢ XOR (xᵢ₊₁ OR xᵢ₊₂). With the two eastern cells supplied,
the inverse computes the earlier value of xᵢ from its later value.
Work east to west through each strip.

1. Put the standard 30-cell low-active receiver stock immediately
   west of moving coordinate −16A with Canal to its west. Rewind
   8A ticks with a blank eastern pair, then one further tick under
   a high pair at coordinate zero.
2. Assemble a final low-pin gate and the n suffix gates in reverse
   order. For each gate rewind the lower region nine ticks with
   fixed pair codes 0, 3, 0, 3, 0, 2, 1, 3, 0. Attach the 16-cell
   word 24652 + 128·pin, low digit first. Append the complement of b
   at coordinate 16(n+1) and then the header 100 with blank east.
3. Rewind B ticks under the fixed header. Translate so the contact
   occurs at physical site 738A + 31. With
   h = 13 − ((4 + 18A − T) mod 13), retain the finite patch from
   site 1 − 41h through 16(n+1) + 1 + 739A + Q + 31 inclusive.

[UniformSynthesis](../../../Rule30/QueueVetoUniformSynthesis.lean) proves that
this exact row agrees with the independently scheduled construction.
At release every cell west of the outgoing result is independent of
the label. The first high reaches the contact on odd parity. A zero
there on even parity sends the stationary report.

## Which source is running

The [two generated tapes](../front/README.md#two-generated-tapes)
and the program (10, 0) are unchanged. The Binary clock has unit
stride and initial age Q. If E denotes the initial source tape age,
the first source state occurs at tick E − Q, strictly between zero
and Q. The proof accounts for that delay in the first simulation
step. The detector watches from tick zero.

At E − Q the entire row agrees with the earlier installation.
All valid commands have unique parses and all live moves have unique
durations. At command M the literal head tap is low at 7A − Q for
the draining branch, or high at 13A − Q for the returning branch.
The external detector has no access to these times.

The initial row distinguishes every nonempty label. The selector is
readable next to the last high cell, up to a width-dependent complement.
The suffix bits appear at their common first-write sites. The
[exchange theorem](../../../Rule30/QueueVetoUniformExchange.lean) proves the
one-cell comparison for each such write. The second write seven
ticks later still reverses the verdict on intervention.

## Checks

```sh
lake build Rule30.QueueVetoUniformExchange
python3 -m unittest discover -s tests -p 'test_queue_veto_uniform.py'
python3 -m research queue_veto_uniform
```

The Python check uses the exact inverse stages with shorter launch,
flight and return times. It omits the long Binary schedule. For all
30 nonempty labels through four bits, it checks the stationary
report up to 15 ticks past its expected date. For each single-bit
neighbor it compares the full possible region of disagreement on
the two unedited trajectories at the selected write. The full
durations and all-time quiet claims are Lean theorems.
