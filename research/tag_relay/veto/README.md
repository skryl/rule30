# Remembering the generated mark after deletion

The [QueueVeto](../../queue_veto/overview/README.md) counterexample has a stationary
implementation with a persistent record. Use precisely the same
source program **1, 0, 00100, ε, ε**, marking a one at phase four.
The underlying Rule 30 installation here uses a Holly register.
The indistinguishability result for the moving Siren installation
still holds.

The [pair theorem](../../../Rule30/TagRelayVetoPair.lean) starts with
`QueueVeto.collision` for an arbitrary clock modulus and arbitrary
lower bound on the prefix. With those same source tapes, a reader
of the stationary column at **−850** can start anywhere from the
end of the critical deletion onward. It needs at most **87,616**
consecutive samples. Every such marked block differs from every
quiet block, including blocks starting at different offsets or
with different initial gap lengths.

## Four inputs on a common program

Choose nonnegative r and s. Write the following input of length
N = 5(r+s+5), with a and b independently variable.

```text
01000 01000 01000 (00000)^r a1000 (00000)^s b0100
```

Only the initial register depends on a and b. At tick zero, sites
4, 6 and 7 expose ¬a, b and 1. The other packet cells can also
vary. The infinite western program and both periodic exteriors are
common to all four assignments for each r,s. The western period
can depend on r,s.

| a,b | Queue after the first N pops | Head at N + 4 | Queue after that pop | Outcome |
| --- | --- | ---: | --- | --- |
| 00 | 000000100 | 0 | 0100 | Empty after five more pops |
| 01 | 0000100100 | 1 | 00100 | Marked, then regenerating |
| 10 | 0001000100 | 0 | 00100 | Quiet and regenerating |
| 11 | 00010100100 | 0 | 100100 | Empty after eight more pops |

The exchanged pair is **10 and 01**. The two surviving queues are
identical. A distinct physical state preserves the earlier decision.

## The unbroken experiment

Let P = 69,537. At **Pk + 66,987**, site **1184** displays the real
head for pop k, with zero on empty. The bits a and b enter that pin
at k = 15 + 5r and k = N − 5. The two admissions determine which
digit eventually reaches the marked position. At k = N + 4, the
generated pin equals ¬a ∧ b. All later commands repeat every five turns.

* Each high at k = N + 7 + 5j issues a fresh 00100 on either
  regenerating input. The high at k + 5 comes from this new word.
* The short Holly detectors fire precisely at **Pk + 965** with
  k ≥ N + 5 and a,b = 01. To test an unknown start, scan the next
  P candidate ticks for the fixed 18,080-sample word at −850.
  The equivalent spatial test uses 18,447 sites starting at −18,929.
* For the exchange, the entire columns differ exactly at **Pk + 1,291**
  for k ≥ N + 5. Before the deletion there is no advance signal on
  the sensor. Both the positive and negative statements hold at
  every tick, including startup.

[The six return maps](../../../Rule30/TagRelayVetoKeys.lean) use the
[general pin circuit](../../../Rule30/TagRelayVetoPort.lean). A lead of 585
commands brings an arbitrary Boolean function of the register to the
18-command crossing. A 189-command return acts on the two waiting
bits and the value actually written there. The rest of the station
uses the original clock, rotations and literal old-digit instructions.

## One-site diagnostics

Make one assignment at 1184 and let the same Rule 30 row continue.
[The edit laws](../../../Rule30/TagRelayVetoEdit.lean) include windows that
cross the change.

1. Replacing a by v changes the generated pin to ¬v ∧ b. Replacing
   b by v gives ¬a ∧ v. Every later pin reads the revised source.
2. On either exchanged input, forcing the generated mark v replaces
   the later alarm status with v even though the actual surviving
   queues coincide.
3. Suppressing any one of the arbitrarily late phase-two highs
   removes **all** subsequent highs. If the register was reporting
   the mark, it stops after that turn. This is an intervention in a
   running register, separate from the ordinary experiment.

[Source](../../../Rule30/TagRelayVetoSource.lean) checks all four trajectories.
[Control](../../../Rule30/TagRelayVetoControl.lean) proves the register and head
laws. [Alarm](../../../Rule30/TagRelayVetoAlarm.lean) supplies the restart test,
[Renew](../../../Rule30/TagRelayVetoRenew.lean) proves the causal results, and
[Pair](../../../Rule30/TagRelayVetoPair.lean) supplies a typed simulation for the
marked target. The target is occurrence of a marked one. Emptying the
tape has a different meaning here.

The unbounded gaps are initialized read-only data. The writable
register has eight states. This experiment addresses the specific
post-deletion ambiguity on this source family and leaves unrestricted
writable queues open.

## Reproduction

```sh
lake build Rule30.TagRelayVetoPair
make orbit_fast preload_fast
python3 -m research tag_relay_veto 01
python3 -m research tag_relay_veto 01 --flip 29
TAG_VETO_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_veto.py -v
```

The [replay](tag_relay_veto.py) computes a finite cone of the infinite
run. The full tests compare both 36-turn columns through tick
2,502,481, including every possible complete alarm window. Separate
local tests exercise all 96 combinations of six gates, eight inputs,
and edited or ordinary contacts.
