# Readback and reusable fan-out on a Rule 30 counter packet

A stored bit can drive the live program bit **from 326 cells behind it**.
The same command returns the result to both positions. A second command
can erase the front inputs completely and leave their OR at the rear for
a later read. These operations use the original 13-tick moving frame of
[the four-state controller](../cross/README.md).

## Two raw inputs and an infinite return

Only sites 21 and 24 of the initial row vary. Their original values
appear at offsets 77 and 403 of a 439-cell packet after 3,354 ticks.
For every n starting at zero, use the following time and center.

```text
tick(n)   =  3354 + 4030 n
center(n) = −1548 − 1860 n
```

Call the bits at offsets 77 and 403 P and H. The theorem
[`Rear.both`](../../../Rule30/TwoFeedbackRearInput.lean) proves

```text
P(n+1) = H(n+1) = NAND(P(n), H(n)).
```

The packet returned by each command is a valid input packet for
the next command. All four input pairs are possible on
the first pass. Later inputs agree, so the closed orbit alternates.
A pair of output sites within one packet does not yet give two
independently routable packets or an unbounded counter.

The same left half-line supplies the command forever. Each gate
determines another 5,890 cells of this profile, independent of the
unread suffix. This gives a computable fixed point. Two returns with
the same left half-line imply an eventually periodic spatial tail by
left permutivity. [`Rear.periodic`](../../../Rule30/TwoFeedbackRearOrbit.lean)
gives one such exterior for every input pair, with a blank right tail.
The proof does not calculate the period length. Python computes only
the exact finite prefix needed for a requested number of samples.
Increasing that number preserves all previously used cells.

## How the read works

The eight packet words are 439-cell prefixes of odd phases of
[the existing distant register](../../../Rule30/RecurrentFar.lean).
Offsets 40, 77 and 403 directly report Y, P and H. Changing just H
in this encoding leaves the first 365 cells identical. Eight clock
turns flip H while preserving Y and P. Sixteen preserve all three.

[128 shielded commands](../../../Rule30/TwoFeedbackRearCodes.lean) followed
by 174 clock turns return **(0, d, d)** with

```text
d = (NOT P) OR ((NOT Y) AND H).
```

The same word handles all eight cases. With Y=0 and P=1 this
reads H into P while retaining H. Prepend eight clocks with Y=0
and it computes NAND(P,H), ready to run again. The search used
a beam of candidate command prefixes on the two packets with
Y=0 and P=1. It favored an early first difference after a clock
lookahead long enough for each candidate command to reach the
rear signal. Lean checks every returned bit of all eight packets
with arbitrary right continuation and arbitrary unread command tape.

## A delayed answer and a single-cell test

1. Issue command 450848 and 163 clocks. This resets (Y,P) to
   (0,1) and writes Y OR P at offsets 365 and 403.
2. Wait any whole number of 16-turn cycles, each lasting 208 ticks.
   Both raw answer sites return. The front 365 cells carry no
   distinction between answers.
3. Apply 24 clocks and the read word. Both P and H now report
   NOR(Y,P), ready for the next gate.

The ordinary run requires no changes. In a comparison run, inverting
only offset 365 at the end of the delay reverses **both** final copies
and restores a legal packet. [`Port.test`](../../../Rule30/TwoFeedbackRearGate.lean)
proves this for every delay, including zero.

## Reproduce

```sh
lake build Rule30.TwoFeedbackRearOrbit
python3 -m unittest discover -s tests -p 'test_two_feedback_rear.py'
python3 -m research two_feedback_rear 1 1 --gates 4
python3 -m research two_feedback_rear 0 1 --store-y 1 --delay 10
python3 -m research two_feedback_rear 0 1 --store-y 1 --delay 10 --invert
```

In the last pair of runs the answer is stored at tick 4,212. The
edited cell is at absolute site −1,579. At tick 8,450 the ordinary
run gives two zeros and the edited run gives two ones.
