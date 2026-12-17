# Bobbin NAND from two independent cells

Two bits in the initial Rule 30 row select the two input records
of the original five-rule [Bobbin](../../forward_loom_bobbin/overview/README.md) cyclic tag
system. **The tape empties exactly when at least one bit is low.**
Every other initial site stays fixed. The run needs no interventions.

The first bit a at site 205 selects B = `00010` or Y = `00100`.
The second bit b at site 200 selects B or X = `01000`. Each high
within a record supplies one of Bobbin's actual pop instructions.

| a | b | Source | Initial residues | After first record | First empty command | First spatial alarm |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | BB | 33 | B0 | 12 | 18,020 |
| 0 | 1 | BX | 31 | X0 | 17 | 35,572 |
| 1 | 0 | YB | 23 | BX | 22 | 53,124 |
| 1 | 1 | YX | 21 | XX | never | never |

The appended 0 in B0 and X0 is a single bit. At five-command
boundaries the terminating cases progress through BX, X0, B0
and finally two zeros. The last two deletions then empty the
binary tape. On the surviving branch XX becomes XY, YY, YX and
then XX again. Both its head and tail are repeatedly generated.

## Physical installation

The initial 14 cells on sites 200 through 213 in increasing order
are `b0011a01001101`. All data farther east are unrestricted.
[Four checked packets](../../../Rule30/TagRelayApexBobbinNandCheck.lean)
share the original [Bobbin landing](../bobbin/README.md)
and its entire western boundary history. The first landing and
thirteen spins cost 468 ticks. Every later visit uses the single
unchanged 17,552-tick Bobbin command.

[The opening](../../../Rule30/TagRelayApexBobbinNand.lean) proves
`independent`, `accepted`, `opened` and `closed`. Each of the
four tag inputs supplies a separate raw pair. The two choices
are copied directly from positions 2 and 6 in the binary source.
Neither record determines the other. [Run](../../../Rule30/TagRelayApexBobbinNandRun.lean)
packages the complete result in `Nand.physical`, with a finite
patch on one common pair of periodic exteriors.

## Every individual command is recoverable

[Simulation](../../../Rule30/TagRelayApexBobbinNandSim.lean) implements
the repository's `Simulation` relation for the ordinary
`CTS.next` function. The opening five-command block starts at
tick 0. Block k, for k ≥ 1, starts at `466 + 17552 (k−1)`.
The commands of each block occupy offsets 0, 1, 2, 3 and 4
from the start. The final command of a full block has the
remaining duration until the next block. These dates are
independent of both inputs. The final two zero deletions fit
before the spatial detector fires.

The [row decoder](../../../Rule30/TagRelayApexBobbinNandRead.lean) takes
only a single current row. Two local Rule 30 updates on cells
2 through 15 give a ten-bit signature on cells 4 through 13.
There are 45 distinct signatures for the five slots of the
eight returning blocks and the five opening slots. A returning
signature selects a literal cursor and tape. An opening signature
also selects six adjacent input cells from the interval 200
through 209. The decoder never consults the observation time.
[Clock](../../../Rule30/TagRelayApexBobbinNandClock.lean) proves
`local_read` and `exact` for every command through the first
empty configuration and forever on the surviving input.
No interpretation of intermediate ticks as additional commands
is required.

## Every tick is checked for false alarms

[Stamp](../../../Rule30/TagRelayApexBobbinNandStamp.lean) identifies
a single 6,210-cell pattern on sites −6181 through 28. Test it
every tick from tick zero. If either bit is low the pattern
first appears at `468 + 17552 (1 + 2a + b)` and recurs every
17,552 ticks. It is absent forever on YX. The separate rolling
test on column −884 reports exactly 2,109 ticks later.

These results cover four binary inputs of length ten. The
simulation uses a bounded dictionary with tapes of length at
most thirteen. They leave the arbitrary-input problem open.

## Replay

```sh
lake build Rule30.TagRelayApexBobbinNandRun
python3 -m research tag_relay_apex_bobbin_nand --details
python3 -m unittest discover -s tests -p test_tag_relay_apex_bobbin_nand.py
```

For each pair the replay evolves one unedited cone. It checks
the literal strip at every tick, decodes every ordinary command,
and verifies the complete western remainder and both forms of
the column test. Tests compare the four landing certificates
and all decoder tables with Lean.
