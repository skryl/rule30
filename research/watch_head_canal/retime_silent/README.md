# Four timing operations that leave an idle line unchanged

The [initial controlled inverter](../retime/README.md) can
disturb a silent line. A second set of fixed controls solves this
specific problem. **On either endless input, every requested low
already holds. The entire Rule 30 history remains unchanged.**
On either halting input, the same schedule acts on the first
arrival time and regenerates a 16-cell packet at each crossing.

The controls remain external interventions on diagnostic runs. The
ordinary unedited packet path implements wire. A mechanism that
generates other controls from an independent program is still needed.

## One schedule for all four inputs

Use the [Split Line sender](../meter_thirteen_split_line/README.md)
at D = 533(n+1). Its program is (0, 1, 01). The two endless inputs
0100 and 1100 send nothing. Input 0110 sends an early packet, called
0 here. Input 1110 sends one 13 ticks later, called 1.

At crossing j, put d = D − 41(j+1) and T = 142 + 129j. The packet
arrives at d on tick T or T+13. The table specifies cells to set low
just before stepping. Each crossing uses only the listed contacts.
The schedule is chosen in advance and is identical for all four runs.

| Operation | Low assignments (time, site) | No packet | Early | Late |
| --- | --- | --- | --- | --- |
| Wire | None | Quiet | 0 | 1 |
| Clear | (T+26, d−5), (T+45, d−7), (T+59, d−24) | Quiet | 0 | 0 |
| Late | (T+40, d−17) | Quiet | 1 | 1 |
| Mirror | (T+26, d−5), (T+52, d−16), (T+59, d−24) | Quiet | 1 | 0 |

Clear and mirror use the same first and last contacts. With a packet
present, those two cells are high before their assignments. The
middle cell in clear is also high. In mirror the middle cell is the
complement of the input timing bit, so it changes only on early
arrivals. The selection between clear and mirror changes the time
and place of just this middle contact.

The output is the first spatial 01 at d−41, accompanied by the same
`0x0ADB` word. Its date is T+129 for output 0 and T+142 for output 1.
A fixed line of 12+13n crossings applies any sequence of the four maps,
one per crossing. If the final timing bit is u, the first remote
1001 at site −3 ends at **1698 + 1677n + 13u**. The alarm still
occurs exactly when the source halts, for the four inputs in this
family. All claims allow an arbitrary suffix starting at D+27.

## Example

Use one mirror followed by eleven wires. The three assignments are
at (168, 487), (194, 476) and (201, 468). Site −3 can be checked
every tick with the same four-reading detector in every case.

| Input | Effective changes | First 1001 at −3 |
| --- | --- | --- |
| 0100 | 0 | Never |
| 1100 | 0 | Never |
| 0110 | 3 | 1711 |
| 1110 | 2 | 1698 |

The construction permits arbitrarily many crossings, while the
information carried by a single packet is one timing bit. Any
composition of unary Boolean functions is again unary. This result
does not supply a general computation or an autonomous halt sender.

## Verification

```sh
python -m research watch_head_canal_retime_silent --gates mirror
python -m research watch_head_canal_retime_silent --gates mirror clear late
python -m unittest discover -s tests -p 'test_watch_head_canal_retime*.py'
python -m research watch_head_canal_retime --lean | diff - Rule30/WatchHeadCanalRetimeTable.lean
lake build Rule30.WatchHeadCanalRetimePlan
```

[Silent](../../../Rule30/WatchHeadCanalRetimeSilent.lean) proves that the
controlled rows on idle inputs equal the entire original orbit, and
checks the three pre-edit values on each positive branch.
[Plan](../../../Rule30/WatchHeadCanalRetimePlan.lean) assigns a gate to each
Boolean function and proves the finite sequence, packet, vertical alarm
and all-time silence results. The raw replay samples finite windows
and verifies that the identity comparison needs zero flips.
