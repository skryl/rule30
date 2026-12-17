# A distinguished halt inside a general Script interpreter

[Oboe.paired](../../../Rule30/CopperOboeResult.lean) accepts **any** finite
two-counter program, initial label, counter values `x,y` and natural
`r`. It constructs two genuine Script inputs to the same eight-phase
tag system. A fixed Rule 30 station reports one distinguished halt
of this program exactly. It remains silent on the entire other branch,
including when the supplied program later halts.

| Counter input | Source execution | Station |
|---|---|---|
| `r, r+x+1` | Reaches dedicated halt 2 after `2r+1` steps | First alarm at `Chant.due` |
| `r+x+1, r` | Enters the supplied state after `2r+2+y` steps | Silent forever |

The [prefix](../../../Rule30/CopperOboeGate.lean) alternately tries to decrement
X and Y. Zero X selects halt 2. Zero Y enters a [loader](../../../Rule30/CopperOboeBoot.lean)
that restores Y while leaving X unchanged. [Job.trajectoryAt](../../../Rule30/CopperOboeJob.lean)
preserves the original counters and relabels only the program counter at **every**
subsequent step. The second branch can represent any computation. Its tag orbit
eventually has the recurring 40-command triples exactly if the supplied program
halts. The first always enters that recurrence.

## Physical contact

[Job.decision](../../../Rule30/CopperOboePrefix.lean) locates one phase-five command in
the first Script sweep. The two real tapes have equal length and share this
rank. The input has already been consumed. The front bit, regenerated from
an X or Y record, is 1 on the first branch and 0 on the second.
[Job.physical](../../../Rule30/CopperOboeWire.lean) gives the unique parse and
transition duration on the moving Rule 30 row at every command. Through the
chosen command the heads are literal physical bits.

Both branches use [one layout](../../../Rule30/CopperOboeDial.lean) fixed by the pair
of starting words and a conservative size bound. Neither the target trajectory
nor a halting-time estimate enters the layout. The periodic exterior is the
usual Chant wall on the left and zeros on the right. The two rows agree at
all sites through 41 through one tick after contact. The ordinary Rule 30
evolutions need no interventions or stop times.

Two separate diagnostic tests show how the signal travels.

* Flipping the real moving head invalidates every parse retaining the
  original head and reverses the later sender pin.
* Flipping the sender pin alone reverses the eventual stationary verdict.

The first edit need not leave the rest of the later row unchanged.
The second conclusion is for the isolated sender edit.

**Limit.** The phase-five head reflects the initial counter order. The
station anticipates this one reachable guard halt. It does not wait for
a terminal triple, test later halts of the supplied program, or solve
the general local halt problem.

## Checks

```sh
lake build Rule30.CopperOboeResult
python3 -m unittest discover -s tests -p 'test_copper_oboe.py'
```

[copper_oboe.py](copper_oboe.py) independently constructs the guarded table
and samples the packed full Script input at the projected address. The tests
also step the counter programs directly. The astronomical Rule 30 runs are
handled by the Lean proofs.
