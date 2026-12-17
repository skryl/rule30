# Exactly one trajectory of complete Canal packets

On **any Rule 30 orbit**, two complete Canal packets belong to one
trajectory. A packet at site `d` and time `t` forces the entire later
sequence. All later complete packets occur exactly at

```text
site d − 41m      time t + 129m      m = 0, 1, 2, …
```

Here [complete](../../../Rule30/WatchHeadCanalPacket.lean) means a phase-11
Canal half-line up through the station and the sixteen bits `0xADB`
immediately to its east, low bit first. The statement is specific to
that medium and phase. Short substrings can occur elsewhere.

## Why another packet cannot appear

[Chain](../../../Rule30/CouplerCopyChain.lean) compares the two putative pulses
at a distant common station. Their infinite western tails force the
locations to agree modulo 41. The earlier packet fixes the first
downstream contact time. The [frontier bound](../../../Rule30/WatchHeadCanalFrontierWindow.lean)
at phase 11 keeps every downstream station dark until the second
packet would arrive. Together these force the exact delay and direction.
A permanently silent half-line on the same medium excludes every
complete packet, including in its past.

For a sender to be fresh, it suffices to rule out the preceding packet
41 cells to its east. The crossing certificates give these contradictions
at a single site of each proposed sender, measured from its station.

| Sender | Delay to emission | Preceding packet age at contact | Site | Packet bit | Sender bit |
|---|---:|---:|---:|---:|---:|
| [Single pin](../../../Rule30/CouplerCopyPulse.lean) | 72 | 57 | +3 | 0 | 1 |
| [Separated pair](../../../Rule30/CouplerCopyDart.lean) | 74 | 55 | +3 | 0 | 1 |
| [Adjacent pair](../../../Rule30/CouplerCopyDart.lean) | 87 | 42 | +6 | 1 | 0 |

A transmitting orbit also has only one spacetime location for a
complete [Dart gate](../../../Rule30/CouplerCopyUnique.lean). The two latencies
could only agree on the same emission by trading thirteen ticks.
At that delay the adjacent gate already has the wrong bit at +3 for
the separated gate.

## What was missed

* [Copy](../copy/README.md) has arbitrarily many real earlier markers.
  [Map](../../../Rule30/CouplerCopyMap.lean) rules out a complete packet at
  every site before the selected launch. It also classifies the finite
  pattern consisting of a packet, its entire road to column zero and
  six phase cells. Every such pattern through the first report lies on
  the same trajectory. On the control it never appears.
* [Echo](../../copper/echo/README.md) regenerates its marker around a changing
  program payload. [The earlier crossing](../../../Rule30/CouplerCopyEcho.lean)
  has the actual pair of moving pins. At that point no complete Dart
  gate exists anywhere. The next selected pair emits the unique
  packet trajectory. The quiet orbit has none.

The miss occurs before packet emission. Once a complete packet exists
it keeps traveling forever. Both constructions still prepare a specific
later contact in advance. An unscheduled connection from the running
payload remains open.

```sh
lake build Rule30.CouplerCopyMap Rule30.CouplerCopyEcho
python3 -m research coupler_copy_chain
python3 -m unittest discover -s tests -p 'test_coupler_copy*.py'
```

The [native checks](coupler_copy_chain.py) replay representative finite
contact cones, mismatch bits and finite roads. The all-site and all-time
statements come from the Lean proofs.
