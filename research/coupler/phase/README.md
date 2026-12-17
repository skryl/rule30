# Exact time needed to read a clock phase

[Badge](../badge/README.md) identifies the input from any eastern
column after its first high. How many more bits would identify the
clock phase there?

For one fixed Badge installation, let D be the first distance west
from the initial eastern edge where the row differs from its moving
frame after 2^k ticks. This is its rank-k tap distance on the
one-tick clock. It can be computed from the input.

**D + 1 consecutive samples from first high are necessary and
sufficient to identify the wake time modulo 2^(k+1).**

* At positions waking t and t + 2^k ticks after installation, the
  first D samples agree. The next samples always disagree.
* Two positions agree through the sample at distance D in time
  exactly when their wake times agree modulo 2^(k+1).
* The Boolean test for a proposed residue uses only the samples
  after wake and a reference word of length D + 1.

[Phase](../../../Rule30/CouplerPhase.lean) gives the general proof.
A rightmost difference moves east at speed one, so comparing
column histories reads a complete moving band. Every first
difference between two ages lies on a tap. Adding the endpoint
of tap k therefore supplies the full band up to the next tap.

[Result](../../../Rule30/CouplerPhaseResult.lean) uses the actual physical
row, with arbitrary input and program. The statement excludes
counting the initial zeros or supplying a site coordinate. The
reference word and the bound depend on the requested phase
precision and the installed row.

For a fixed precision this tests the strobe without a supplied
date. Every residue occurs at arbitrarily late positions. Phase
alone cannot certify that a particular command was reached.

```sh
lake build Rule30.CouplerPhaseResult
python3 -m unittest discover -s tests -p test_coupler_phase.py
```

The native test compares the first six taps and all pairs of
65 stationary stations in three short installations.
