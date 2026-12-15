# Live terminal choices on a two-counter prefix

Import `Rule30.TwoReachFinish`. The namespace is
`Rule30.Two.Reach.High.Finish`. The input is a program, an initial
state, a threshold T, an instruction budget n and a set of labels.
Two alternative physical endings use the same compiler.

* `pulse` gives a stationary alarm for membership of the final label,
  at all ticks. With the halting labels, `bounded` accepts exactly
  when the machine halts within n steps. The row has finite data
  between a period-two left background and a blank right background.
* `run_ready` gives a finite blank-exterior row. The answer steers a
  physical countdown, then an arbitrary list of adaptive operations
  receives the answer and a fresh guard. The answer determines both
  the release time and the location. Both choices recover the same
  pending tape. This ending has no stationary alarm claim.

## A decision on the actual stored flags

Take the program with three labels. Label 0 decrements X and jumps
to 1 on success or 2 on zero. Label 1 increments Y and returns to 0.
Label 2 halts. Start with Y = T > 0 and either X = i or X = i + T.
After i instruction pairs both paths reach label 0, with the same
residual class and Y = T + i. The X values 0 and T have the same
class. The actual stored flag distinguishes them.

For n = 2i + 2, `Select.alarm` proves that toggling just the X cell at
the last pair exchanges the presence and absence of the pulse, at
the same absolute deadline. On the second ending, `Select.travels`
proves that the same edit sends the opposite guarded bit to the
same sequence of pending operations. The edited run starts at the
intervention time and uses the original spatial coordinates.
`one` states exactly which site changed.

## Physical cost and scope

The last block handles 0, 1 or 2 instructions. Every block visits
all 25 classes per label. The miss action is identity, so the
new `gate` needs three copies of the query and four fixed maps.
A query with L Barrington pins costs 40 + 9L turns in its slot.
`length` counts all slots plus ten final turns. The count C depends
on the arity, entry, T and n. It is independent of the operands,
the other program entries and the selected labels.

The stationary time is 13 × 2049 × (C + 106) + 4.
For the adaptive ending let w be the number of pending tape cells
and k the free delay parameter. Put

```
N = 4^floor((w+2)/3) × 2^((w+2) mod 3) × (k+1)
W = 143 + 940 × (576N - 8) + 7569
L = 122 + 472320N + 129280N × answer
```

The finite input occupies sites from −19C − W − w through 7.
The resumed packet begins at site 2 − 6C + L − W at tick
13C + 2 + L. The exact difference in both coordinates is 129280N.
`blank`, `separation`, `execute` and `revise` cover finite support,
the gap, the observed motion and the edited execution.

This is a finite-horizon construction. The class tests still use
bounded reachability formulas. The continuation uses exponential
space in w. No result here gives an unbounded interpreter on one
finite input.

Run `python3 -m unittest discover -s tests -p test_two_reach_finish.py`.
The tests check the formulas, final maps, full compiler lengths
and independent timing formulas. The raw cone checks replay the
enabled final slot, output map, edit and guard. The full large
prefix and the adaptive countdown are covered by Lean.
