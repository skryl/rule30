# An arithmetic operand from elapsed time

Import `Rule30.TwoReachRaceTiming` and open `Rule30.Two.Reach.Race.Timed`.
Theorems `operands` and `complete` extend the [first-halt decision](TWO_REACH_RACE_FEEDBACK.md).
One finite row with two blank tails carries both jobs, a four-entry Boolean
table, a subtraction operand A, a second bank B, a phase z, and a positive
budget N. The event and the duration are determined during the run.

## Arithmetic

The first-halt coincidence bit E and a free bit q appear in the same packet.
The physical gate writes f(q,E). The first bank subtracts this bit. Its borrow
u is true exactly when the gate is high and A = 0. The next stage generates
a distance corresponding to n = u N. `Setup.one` proves that loading q changes
exactly one initial cell. `Setup.steer` also permits a single inversion at the
decision site in the running machine. `actual` gives the absolute displacement
and time after this edit.

At each opening m from 0 through n the following hold together.

* A binary elapsed register reads (z + m) mod 2^(k+1), from k+1 sampled
  sites. The value is correct throughout the first 5,912 ticks of that
  opening and again at bank completion.
* The signed pair begins at one. A raw pulse at relative tick 5,911
  equals [m = n]. It moves one unit from the pair to B at the last opening.
  The bank holds B at the earlier openings.
* With w+1 base-four digits, the actual carry c is [m = n] [B + 1 = 4^(w+1)].
  This bit travels across a blank gap toward the low timing bit p = (z + m) mod 2.
  For an even gap Rule 30 writes p XOR c and a true guard. For an odd gap it
  flips a neighboring bit in two ticks exactly when p = c. The latter read
  compares that target before and after the update.

`intervention` compares the two outputs at the same fixed first opening.
Inverting the decision bit changes this output exactly when A = 0 and B is
maximal. `generated` treats the selected final opening. With zero starting
phase, sufficient width, A = 0 and f(q,E) = E, the final elapsed operand is
N for coincidence and zero otherwise. `complete` eliminates the source
horizon when the first job has at most five labels. Both jobs must halt at
the same time for a positive result.

## Construction and cost

The upper arithmetic strip returns on a period P = 129280 S where
S = 4^floor((18+16w)/3) 2^((18+16w) mod 3). The loader uses 576 S N − 8
Compass slots. Below the bank it presets a blank gap at the closing tick,
then a single auxiliary one farther down. The rightmost change after
P 2^i ticks gives tap i. Exact motion of the auxiliary one bounds this
finite search. The timing strip depth is at most 19 + 16w + 2P(1 + 2^k).
The tap locations depend only on the arithmetic bank and the chosen
precision. In particular, neither the first-halt coincidence nor any
computed arrival date is an input to the loader.

The smallest P is 529,530,880 ticks. Even N = 1 and w = 0 require
1,934,616,160 ticks of Compass motion. The Lean proofs cover all these
scales. The Python checks exhaust the local transfer cones, test both
collision parities and verify the generic elapsed-register construction
on a short returning strip. They do not replay the full long-period row.

The hardware supplies either 0 or N complete passes from one live selection.
It uses a finite blank-tail input for each requested precision and budget.
A general reprogrammable two-counter machine with unbounded reusable
arithmetic remains open.

```sh
lake build Rule30.TwoReachRaceTiming
python3 -m unittest discover -s tests -p test_two_reach_race_timing.py
```
