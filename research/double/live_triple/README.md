# Three physical inputs per two-counter instruction bit

[Triple.bounded](../../../Rule30/DoubleLiveRouteTriple.lean) lets each label
supply four different ordinary instructions, selected by the two
**simultaneous** positivity tests. Each entry can increment, branch
and debit, or halt. Taking the same table four times gives any
ordinary two-counter program. The row is compiled for a finite
instruction horizon H. Every output, including all clock markers, is
sampled at **site 1, ticks 64n+55** on the same Rule 30 orbit.

The observer receives only the number of labels and this binary
sequence. It scans to the first marker for its chosen direction and
times the remaining delay with the [reflected clock](../live_mirror/README.md).
H still sets the installation size, one elapsed-interval timer can
grow with H, and the halt signal is sampled at visits. An unselected
packet can also report halt. Changing the read path never rewrites
the distant packets.

## A single physical AND of three independent pins

Let P,X,Y be a program pin and two operand pins. Site 0 has the
prescribed levels P at phase 45, NOT X at phase 49 and NOT Y at
phase 51. All other phases are high. The encoder solves for the
west half-line and uses the same alternating and blank tails for
every finite input. The local proofs allow any right exterior.

[Triple.Fits.gate](../../../Rule30/DoubleLiveRouteTripleCore.lean) gives all
four literal values below at site 1 of each slot.

| Phase | Value |
|---:|---|
| 46 | NOT P |
| 50 | (NOT P) XOR X |
| 52 | (NOT P) XOR X XOR Y |
| 55 | P AND X AND Y |

A single flip of site 1 at phase 46, 50 or 52 changes just the
corresponding pin. [Triple.toggle](../../../Rule30/DoubleLiveRouteTripleWrite.lean)
proves whole-row equality from that tick onward to the orbit of the
modified train, including the unbounded future. This is a causal
gate. Its output responds to any of the three physical inputs.

## How a packet works

Number candidate outcomes by d = u+2v with u,v in {0,1}. Each
output bit j has four consecutive slots, at offsets 4(j+1)+d. The
program pin contains the value for the hypothetical case (u,v),
including the appropriate positive or zero DECJZ exit. It has no
access to either actual input. The X pin tests whether the first
threshold matches u. Independently the Y pin checks the second
against v. [Triple.independent](../../../Rule30/DoubleLiveRouteTripleTape.lean)
proves this separation.

Exactly one candidate has both pins enabled.
[Triple.physical](../../../Rule30/DoubleLiveRouteTriple.lean) gives the
selected bit at that candidate's physical cell and **literal zeros**
at all three others. The observer ORs the four outputs and uses the
same [Grid](../live_grid/README.md) fields for the two tests, current
label, halt bit and six possible outgoing words. For M labels, the
packet length is 4·(5+7·bitlength(M)) slots. The first slot marks a
data packet. In gaps, slots 1 and 2 give the orientation and end
flags and slots 3 to 8 carry the six possible midpoint markers.

## Checks

```sh
lake build Rule30.DoubleLiveRouteTripleSwitch
python3 -m unittest discover -s tests -p test_double_live_triple.py
python3 -m research double_live_triple 0 1
python3 -c 'from research.double.live_triple.double_live_triple import switch; print(switch(), switch("left"))'
```

The example has just one label. It increments X if X is empty,
increments Y if only Y is empty and halts when both are occupied.
With X = 0 and Y = 1, the second visit begins at tick 147456 and
reports halt. The Python checks also compare 24 single-pin edits
with fresh installations, covering all eight input triples and
all three pins. Longer arithmetic checks exercise the reflected
clock separately from the actual physical cone tests.

## Any one of three edits changes both later tests and halt

[Switch.steering](../../../Rule30/DoubleLiveRouteTripleSwitch.lean) starts with
both counters equal to 1. At label 0, when both are positive, DEC X
goes to label 2. Otherwise label 0 increments X and returns to 0.
Label 2 debits Y and jumps to the halt on label 1.

At slot 51 the high bit of the successor word is one. Flipping
**site 1 at just one of ticks 3310, 3314 or 3316** reverses the
program, X or Y pin respectively. Each intervention changes the
same physical AND at tick 3319 from one to zero. Every other
phase-55 reading remains identical. The successor becomes label 0.

| Run | First return | Second return | Registers | Sampled halt through H = 2 |
|---|---:|---:|---|---|
| Unedited | 2334720 | 4212224 | (0,0) | yes |
| Any one edit | 2354176 | 4377600 | (1,1) | no |

The measured delays change which subsequent gates are read. The
Lean proof covers both full paths. Python `switch` samples the exact
physical prefix through tick 3319, then uses the proved untouched
gate outputs to check the remaining clock and path arithmetically.
