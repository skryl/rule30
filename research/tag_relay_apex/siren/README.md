# An autonomous Siren sender and receiver

A live generated one selects the first `0110` of a restricted
[Siren](../../compass/siren/README.md) computation. After four older zeros leave
the queue, **four adjacent Rule 30 sites carry 0110**. The same
packet then arrives every 17,380 ticks. A fixed vertical detector at
site −884 reports every intact transmission, and stays silent forever
on the live ordinary computation and the draining inputs.

Two one-site experiments have different effects. Clearing the
generated head before the first write prevents every report.
Clearing the first one of an actual transmitted `0110` suppresses
that report and allows the next packet to arrive intact.

The source is a specific two-phase marked cyclic tag system on four
initial words. The physical register distinguishes eight cases. It
represents every nonempty train consisting only of flags by the same
label. The number of flags grows without bound in the source. The
register preserves the heads and writes but cannot recover that
number. This leaves the interface to an arbitrary moving queue open.

## Reproduce the two interventions

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_siren 1 --scan
python3 -m research tag_relay_apex_siren 10 --scan
python3 -m research tag_relay_apex_siren 1 --scan --suppress
python3 -m research tag_relay_apex_siren 1 --scan --lose 3 4
python3 -m unittest discover -s tests -p test_tag_relay_apex_siren.py -v
lake build Rule30.TagRelayApexSirenVeto
```

Visit numbers start at zero. The unedited seed and western tape are
identical in the three experiments on input `1`. The optional changes
are comparisons on the evolved rows. The script samples the packet
before applying a loss at that tick. Its source column is an independent
simulation used for checking the physical measurements. The scan
examines every alignment of the sensor trace. The executable constructs
the finite western prefix needed for the selected visits. The Lean
proof supplies one periodic exterior for unlimited visits.

## From the original source to the wire

Phase zero writes `10` on a one. Phase one is marked. The
[actual Siren compiler](../../../Rule30/CompassSirenCode.lean) turns these
rules into eight appendants, in order.

```text
10000000, 0110, 0110, ε, 0110, 0110, 0110, ε
```

Each return accounts for four compiled pops. The ordinary input
`10` circulates through `10 → 010 → 10` forever. It repeatedly
executes the unmarked write, and always reads zero at the marked phase.
Inputs `0` and `ε` also remain silent. The input `1` gives the following
unedited trajectory.

| Visit | Start tick | Label | Compiled source at entry | Appended | Wire at +2066 |
| --- | ---: | ---: | --- | --- | --- |
| 0 | 0 | 13 | 1000 | 10000000 | 0000 |
| 1 | 17380 | 15 | 10000000 | 0110 | 0000 |
| 2 | 34760 | 12 | 00000110 | ε | 0000 |
| 3 | 52140 | 5 | 0110 | 01100110 | 0110 |
| 4 | 69520 | 5 | 01100110 | 01100110 | 0110 |
| 5 | 86900 | 5 | 011001100110 | 01100110 | 0110 |

At the fifth compiled pop the real queue consists of three unused
zeros, the complete older block `0000`, then the new `0110`.
[Source.generated](../../../Rule30/TagRelayApexSirenSource.lean) proves this
exact queue. From visit three onward each group of four pops consumes
one flag and writes two fresh copies. `Source.grows` proves that at
visit 3+n the source holds exactly n+1 flags. `Source.Holds.pop`
preserves the actual four-pop transition for every visit.

## Physical measurements

One [landing](../../../Rule30/TagRelayApexSirenLand.lean) is used at every
visit, with fixed keys 291166, 70467, 234614, 5467, thirteen spins
and eight extra spins. Its western tape has no phase or source
argument. The [return proof](../../../Rule30/TagRelayApexSiren.lean) also
covers the ordinary cycle 3 ↔ 6 and the empty transition 4 → 8 → 8.

At offset 16,992 the 38 received cells begin at +165.
[The reading theorem](../../../Rule30/TagRelayApexSirenRead.lean) gives
the following observations at every return.

* Sites +180, +174, +187 and +199 in that order give the four
  consumed bits. Highs at both +172 and +183 designate an empty
  input. The message also determines the entire emitted word.
* Site +193 is high exactly on the intermediate queue `00000110`.
* At offset 2,066, sites −877 through −874 in order give
  [0110 or 0000](../../../Rule30/TagRelayApexSirenPacket.lean). The former
  occurs exactly when a flag is at the front of the compiled tape.
  At offset 2,115 site −884 is high exactly for that flag.

The [Beacon](../beacon/README.md) searches one column without
a visit counter. Either 16 fixed samples or the consecutive
3,286-tick word suffices. An unedited input `1` gives matches
starting at 54,249, 71,629, 89,009 and every 17,380 ticks thereafter.

## Suppression at the sender and loss in transit

* At tick **34,372**, clearing the generated one at **+180**
  leaves the four older zeros and prevents the append. Applying that
  same clamp to any of the other seven reachable labels preserves
  its ordinary return. [Clamp.veto](../../../Rule30/TagRelayApexSirenVeto.lean)
  rules out every detector match, including windows straddling the edit.
* At tick **54,206**, the new packet is already `0110` at sites
  −877 through −874. Clearing **−876** makes it `0010`. The
  [retry theorem](../../../Rule30/TagRelayApexSirenRetry.lean) allows arbitrary
  selections of these physical losses. The detector misses precisely
  the damaged transmissions. Dropping the first two gives a first
  match at 89,009.

[Siren.physical](../../../Rule30/TagRelayApexSirenPhysical.lean) ties the
detector directly to reaching the original marked phase with an active
one, under one encoding on common periodic backgrounds. The same
equivalence holds if every point in time has some later loss-free visit.
Even without that assumption, `Siren.intermittent` excludes spurious
reports at every tick.
