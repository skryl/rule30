# Recorded searches

These files preserve finite searches and timing measurements. Each
`.json` file holds one object. Each line of a `.jsonl` file holds one run
or a group of runs with shared parameters. Read the bounds before
drawing conclusions. The [Lean proofs](../Rule30/README.md) are checked
independently.

## Follow a candidate

In [z3.json](z3.json), a six-cell encoding passes two steps for inputs
up to length two. The `extended_failure` field shows what happens on input
`1` at tick 30. The expected head is 1 and the observed bit is 0.
[sweep.jsonl](sweep.jsonl) records the native search across widths and
strides. [refine.jsonl](refine.jsonl) tests the three surviving parameter
pairs at the next bound. None survives. [benchmark.json](benchmark.json)
compares speeds on one machine.

## Find an experiment

| Records | What they measure |
| --- | --- |
| [carrier.json](carrier.json) and [register.json](register.json) | A periodic background, gate timings and two-bit instruction sequences. |
| [wire.json](wire.json) and [clocks.json](clocks.json) | Returning words and clock locations. A null site means the search reached its width limit. |
| [passes.jsonl](passes.jsonl) and [context.jsonl](context.jsonl) | How many layouts survive each queue test, first reading one slot, then including neighboring cells. |
| [exteriors.jsonl](exteriors.jsonl) and [boundary.jsonl](boundary.jsonl) | Solver results and a separate enumeration of shared exterior bits. Two solver queries timed out. The enumeration resolves both. |
| [silence.jsonl](silence.jsonl) | Five-cell alarm patterns seen on inputs known to run forever. |
| [feedback.jsonl](feedback.jsonl) | Candidate layouts and the first failed checks in the [feedback search](../research/general/feedback/README.md). |

## Check a record

Run from the repository root. These Python checks need no native build.
`cmp` prints nothing when the output matches.

```sh
python3 -m research carrier | cmp - results/carrier.json
python3 -m research register --search | cmp - results/register.json
python3 -m unittest discover -s tests/python/general -p 'test_carrier.py'
```

To rerun the refinement, install the [Python dependencies](../requirements.txt),
then use the [native tools](../native/README.md) from the repository root.

```sh
make fast
python3 -m research experiments refine --threads 1
```

The [runner](../research/general/experiments/experiments.py) reads the saved
sweep and prints three records. Compare counts and witnesses across machines.
Backend names and elapsed times can differ. See the [search guide](../guide/search.md)
for the full sweeps.
