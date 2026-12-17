# Three consecutive generated tapes

The cyclic tag system `(0,1,01)` starts with `pq1`. Put two input cells
at `533n+52` and `533n+54` on the phase-11 Canal background. They
hold `!p` and `q`. All other cells are the natural medium. Take any
positive integer `n` and put `L = 1677n`.

[Train](../ballot_train/README.md) gives two generated tests, one editable
per run. Moving the second test and adding a third allows **every
subset of three single-cell interventions in the same run**. The
ordinary simulation uses no edits. The diagnostics use fresh copies
of that same simulation. The formulas below describe physical bits
immediately after an optional flip in each row. Write `f = p AND q`
and let `u,v,w` be the three flip flags.

| Command | Tick | Site | Bit | Tape in that row |
| --- | --- | --- | --- | --- |
| 8 | L+63 | 50 | f XOR u | include site 49 iff set, then site 47 |
| 9 | L+125 | 26 | complement of f XOR u XOR v | include site 25 iff set, then site 24 |
| 10 | L+145 | 19 | f XOR u XOR v XOR w | complement this site |
| 11 | L+229 | −3 | final sample of the vertical alarm | empty iff the alarm fires |

The first two edits exchange `1` and `01` at the instant of deletion.
The last edit exchanges the singleton tapes `0` and `1`. In particular,
deleting the optional leading zero at command 8 changes command 9
after 62 ordinary steps. Editing the new tape changes the payload of
command 10 after another 20 steps. Any two edits restore the original
halt decision, even on the arriving train.

For all 32 histories a positive final bit gives first `01` at sites
0 and 1 at tick L+221, with word `0x0adb` immediately east, low
bit first. The stationary column at −3 sees its **first** `1001` ending
at L+229. A negative final bit leaves the column silent forever.
After a negative decision the tape readings continue with period
three. The readings at commands 0–7 and 11 onward use the same
sites and dates as [Gate](../ballot_gate/README.md). Reading times are
increasing and independent of the tape contents.

## Verification

`lake build Rule30.CanalBallotThreeTag` checks the following in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three`.

* `supplied` derives a 126-bit arriving window or a 150-bit quiet
  window from the actual row after an arbitrary flight. `One.probes`
  and `sense` give the cell values. The finite transitions admit a
  fresh unconstrained bit on every eastern boundary update.
* `One.send` proves delivery. `One.closed` derives a phase-7 lock for
  all nontrivial negative paths. `dark` also handles untouched quiet
  inputs. `outcome` supplies the alarm equivalence and its first tick.
* `display` proves each tape using the representative input for the
  cumulative edit parity at that command. Its premise stops the
  display after the first empty tape. `simulation` specializes to
  the ordinary, unedited Rule 30 orbit.

The replay independently executes the tag program, modifies the
tapes at the selected steps, compares each tape with the cells,
and checks the first alarm by scanning every tick.

```sh
python -m research canal_ballot_three 11 --distance 3 --switches 011
python -m research canal_ballot_three 00 --distance 1 --switches 111
python -m unittest discover -s tests -p test_canal_ballot_three.py
```

The distance controls waiting time. The program and initial word
family remain fixed. The three optional interventions diagnose
causality. Generating arbitrary future control inputs from a growing
tag tape remains open.
