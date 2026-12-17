# Recovering damaged and intact Siren reports

The physical [one-cell packet loss](../siren_retry/README.md)
leaves its own recognizable signal at site −884. A second rolling test
there recovers **every genuine transmission** even if the first one
of every emitted `0110` is cleared. It also tells which transmissions
suffered this fault.

| Packet at −877 through −874 | Prefix on site −884 | Prefix start within visit |
| --- | --- | ---: |
| `0110` intact | `0111001` | 2109 |
| `0110` damaged to `0010` | `0011001` | 2104 |
| `0000`, with or without attempted clear | neither | — |

The prefix uniqueness proofs cover the controlled signal including its
initial transient. To close the remaining gap at every return, both
tests share high samples at offsets 417, 816, 1207, 1603, 1997, 2394,
2787 and 3183 from the **intact** prefix start. Equivalently their
offsets from the damaged start are five greater.

The combined detector slides over every possible start `s`. It accepts
either a damaged match at `s` or an intact match at `s+5`. The sparse
version reads 20 distinct samples in total, including the two overlapping
prefixes. The dense version checks the appropriate template of 3194 or
3189 samples. Both have the same final window boundary at `s+3193`,
which is offset 5297 in an accepted visit. The sparse version's last
required high is five ticks earlier. Neither detector reads a clock, a
fault indicator or the sender.

For any of the four [Siren source inputs](../siren/README.md),
any schedule of attempted clears, and any tick, the combined detector
accepts exactly at `17380 n + 2104` for those visits where the source
after `4 n` pops begins with `0110`. For seed `1` this means every
`n ≥ 3`. The other three seeds produce no report. With all flags
damaged, the original intact detector is silent forever while the combined
detector continues reporting. It recognizes the residual disturbance
from this particular clear. The result does not establish robustness to
other faults or to complete destruction of the channel. The finite head
quotient and the source restrictions of Siren remain in force.

[LossDetect](../../../Rule30/TagRelayApexLossDetect.lean) gives the general
station and theorems `Loss.Detect.exactly` and `report_iff`. They permit
arbitrary trajectories and a count `m` of shared high probes spaced
in blocks of 395 ticks. Theorems `unique` and `absent` distinguish the
new prefix from every ordinary and intact phase. [SirenRescue](../../../Rule30/TagRelayApexSirenRescue.lean)
uses `m = 8` to prove the full physical statement, including
`Siren.Drop.all_hit` and `encoding_rescue`.

```sh
lake build Rule30.TagRelayApexSirenRescue
python3 -m research tag_relay_apex_loss_detect 1 --steps 6 --faults 0 1 2 3 4 5
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_loss_detect.py'
```

The all-damaged example has no intact detections and has combined
starts 54244, 71624 and 89004. Both detectors are run directly on the
same sampled physical column.
