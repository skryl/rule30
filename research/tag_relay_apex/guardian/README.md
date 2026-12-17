# Regenerating a completely erased Siren packet

Guardian emits literal `0110` flags in Rule 30. Clearing **both** high
cells of an already generated flag produces `0000` and suppresses every
report of that visit at the fixed station. The receiver then gets a
different message. A common landing accepts either message and regenerates
the next real flag. This repeats through arbitrarily many losses.

The same command handles the four [Siren inputs](../siren/README.md)
and every interleaving of intact transmissions, first-one clears and
complete clears. The fault at a specified visit is the only intervention.
The physical sender receives no fault schedule, acknowledgement or
detector result.

## Where the change happens

One visit lasts 17122 Rule 30 ticks. The coordinates stay fixed. At
offset 2066 the ordinary step produces the packet at sites −877 through
−874. The selected clear then acts before the next measurement.

| Intervention on a flag | Observed cells | First lane delay | Message at 16782 | Next state | Report |
| --- | --- | ---: | ---: | ---: | --- |
| none | `0110` | 0 | 5 | 5 | intact |
| clear −876 | `0010` | 0 | 5 | 5 | damaged |
| clear −876 and −875 | `0000` | 2 | 6 | 5 | none |

Ordinary launches produce `0000` before any intervention. Both clears are
ineffective there. The message is the whole 38-bit window at 144 through
181. A complete loss enters the phase-six lane just 14 ticks after the
edit, at offset 2080. The altered delay and the original western
continuation hold for any aligned Apex receiver handling delay two.
The marked arrival is 18 ticks later at the receiver rail. The final
message still arrives on the common read date.

The 369-cell landing uses keys 5538, 70467, 234614 and 5467 followed by
thirteen spins. Five more spins restore the laboratory coordinates.
Its full return table, in hexadecimal input order, is `959b3553991315c1`.
Reserving incoming message 6 for total loss keeps it separate from every
live ordinary state.

| Source seed | Physical boundary labels |
| --- | --- |
| `1` | 14 → 12 → 1 → 5 → 5 → … |
| `10` | 11 → 3 → 11 → 3 → … |
| `0` | 8 → 9 → 9 → … |
| empty | 9 → 9 → … |

The 38-bit return also retains source information. Offsets here are
zero-based relative to site 144. Offset 30 indicates presence, 14 reads
the compiled head bit, 34 distinguishes the queued flag, and the AND of
13 and 2 indicates a completely erased flag. A fixed set of taps
recovers the whole four-bit block and its appendant on every visit,
including the alternate phase-six message. This is the same finite
source quotient as Siren. The physical controller does not store the
unbounded length of the pure flag train.

## The fixed station

The [two-pattern detector](../loss_detect/README.md) uses site
−884 alone. On complete loss that site has the ordinary baseline at
every controlled sample through offset 14095. The shared high probes
exclude every remaining false start, including across the boundary.
For either the dense or sparse test, a report starts exactly at
`17122 n + 2104` where the compiled source after `4 n` pops begins with
a flag and that flag was not completely cleared.

For input `1` and `m` initial complete losses, the first report starts
at `17122 (3+m) + 2104` if the next packet gets through. If all packets
are completely cleared this station stays silent, though the receiver
continues regenerating flags. The three controls never report. The
claims cover the two specified kinds of clears, with arbitrary choices
on each visit. They give no protection against other corruptions.

## Checks

- [LossBlankLane](../../../Rule30/TagRelayApexLossBlankLane.lean) certifies the
  fourteen-tick reentry and the two delayed contact wires.
- [LossBlank](../../../Rule30/TagRelayApexLossBlank.lean) proves the receiver result
  and the silent column.
- [GuardianLand](../../../Rule30/TagRelayApexGuardianLand.lean) checks every
  landing with the same western trace. [Guardian](../../../Rule30/TagRelayApexGuardian.lean)
  establishes the common encoding and the recovery map.
- [GuardianFlight](../../../Rule30/TagRelayApexGuardianFlight.lean) proves the
  trajectories with faults, physical cells and subsequent returns.
  [GuardianRead](../../../Rule30/TagRelayApexGuardianRead.lean) gives the message
  taps and the exact sites changed by every fault.
- [GuardianReceive](../../../Rule30/TagRelayApexGuardianReceive.lean) proves
  `Guardian.retry`, `first`, `recurring` and `complete` for actual source
  heads and all detector starts.

```sh
lake build Rule30.TagRelayApexGuardianReceive
python3 -m research tag_relay_apex_guardian 1 --steps 7 --blank 0 1 2 3 4 --nick 5
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_guardian.py'
```

The replay runs one packed light cone. It compares the source after the
evolution, checks the entire next western command, and scans the station
at every possible start. The example has three ineffective attempts,
two complete losses, one damaged delivery and one intact delivery. The
only normalized report starts are 87714 and 104836.
