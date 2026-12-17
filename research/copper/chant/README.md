# A regenerated middle high reaches a fixed station

[Chant](../../../Rule30/CopperChantResult.lean) puts an actual high of the eight-phase
Latch on a westward sender. There can be arbitrarily many earlier complete
signatures. The first `01` at fixed sites 0 and 1 occurs **during the third
high** of the selected signature. The matched control runs forever and
never gives that report.

The theorem applies to every Latch appendant P, including the fixed
interpreter payload. The two input tapes are restricted. Neither touches
the phase-five appendant, so this result does not exercise its simulated
interpreter.

## The two live sources

Let k = 40(n + 1) + 10 for n ≥ 0. Count from command zero.

* The short tape is the standard singleton `10000000`. Its regenerated
  highs recur at residues 0, 10, 20 and 34 modulo 40. The first three
  form the signature.
* The long tape extends that singleton by one high and k − 9 zeros.
  After the initial k commands it contains two copies of the phase-zero
  appendant and enters a 48-cycle. Its highs in that cycle occur at
  offsets 2, 14, 30 and 38. Neither the initial tape nor this live orbit
  produces three highs spaced ten apart.

The [proof](../../../Rule30/CopperChantPattern.lean) checks the 48-cycle on one
empty payload, then proves each step is unchanged for arbitrary P. The
40-cycle follows from the Latch invariant.

## What drives the signal

The loader takes P, n and a tape. Its physical geometry depends only on
P and n. For stride p it uses one contact time T = p(2053 × 2^k − 517).
The two inputs feed the usual Binary age into the same calibration.
Their ages differ by exactly 2^(k+1).

At T the entire rows differ on just one site. On the short input this
site is literally the moving rank k + 1 tap as command k starts. Its
value is the actual regenerated middle high. The other orbit is still
in its first command at T. Its low is a control value, not a second
aligned command. The initial patches can differ at many sites.

One ordinary update inverts that pin into the input of the active-low
[Canal sender](../../../Rule30/CouplerBit.lean). There are 2T + 2 links. The first
report at 259T + 331 falls strictly between launches k + 10 and k + 11.
Changing only the middle high at the contact exchanges the entire
future with the quiet branch and invalidates every high-headed parse of
the original reader. This change is a diagnostic. Both ordinary runs
are unedited.

## Scope

Every command on both histories has its exact moving parse and one
positive duration. All n + 1 earlier signatures are genuine raw launches
on the short orbit. The station is monitored from tick zero.

The sender is **scheduled**. It does not authenticate the three highs
together and the signal is already in transit before the third high.
The same singleton can be mounted at arbitrarily late selected cycles
by changing the finite preparation. A fixed installation able to find a
cycle beginning at an unknown runtime remains open.

```sh
lake build Rule30.CopperChantResult
python3 -m unittest discover -s tests -p 'test_copper_chant.py'
python3 -m research copper_chant
```

The replay checks ordinary source commands, exact integer timing and the
local sender from its contact row. The huge initial patch and all-time
veto are covered by the Lean proof.
