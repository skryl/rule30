# Two stored choices meet at a stationary writer

The first delivery writes 0001 or leaves a vacancy. After the whole
western region and ten eastern sites have cleared, a copy of the
older bit and the later bit arrive side by side. **One Rule 30
update takes their conjunction.** The positive branch issues 11
and misses the next odd beat. Every other branch restores the
writer at the same place for an arbitrary continuation.

On the family of continuations `(00)^d 1^n`, the two equal inputs
eventually signal. The mixed inputs keep every odd beat high and
write another n+1 ordinary packets before the cyclic tail. Both d
and n are unrestricted.

| b c | First issue | Second issue | First double low starts |
| --- | --- | --- | ---: |
| 0 0 | vacant | vacant | 660 + 40d |
| 0 1 | vacant | 0001 | never |
| 1 0 | 0001 | vacant | never |
| 1 1 | 0001 | 11 | 526 |

## One tape, one stationary detector

The source is [Seam](../seam/README.md) with cyclic program
`(01, 11, 00, 0001)`. For raw bits b, c and any finite word w, take
`0 b 0 c w`, expand each letter x to x010, and append 1000. The
signal convention is the first issue of 11. The first sweep
generates one 00 per group and a preceding 01 for each high
letter. The sentinel generates one final 01. On the second sweep,
the two selected slots have command indices

```
23 + 4|w|
27 + 2b + 4|w|
```

These are the second commands of the optional pair when present,
or of the compulsory 00 when vacant. The first populated slot
issues 0001 behind the unread tape. It is still there when the
later choice arrives. The second populated slot issues either
0001 or 11.

The physical encoding uses redundancy. Its eleven initial frames
carry `00000 b b 00 c c`. Each frame uses the raw temporal bits
`0111 x111 0111 0111 0111`. The two b positions are 104 and 124.
The two c positions are 184 and 204. There are no other input
choices in the transfer. A common 48 high ticks follow. The east
starts at 106 for all four rows. The first contacts occur after
both choices have been loaded.

| Tick | Physical observation |
| ---: | --- |
| 268 | All four rows agree everywhere through site 15. |
| 405 | Sites 0 through 4 contain `1 1 b 0 0`. |
| 406 | Sites 0 through 3 contain `0 0 !b b`. |
| 454 | All four rows agree everywhere through site 10. |
| 525 | Sites 0 through 2 contain `1 !b !c`. |
| 526 | Site 0 is low. Site 1 is b AND c. |
| 527 | Site 0 is low exactly when both inputs were high. |
| 640 | Every surviving branch is a live writer for w. |

At both deliveries, the same local rule reads the packet. If site
1 is high, use sites 3 and 4. Otherwise, if sites 2 and 3 are
01, use sites 0 through 3. All other cases are vacant. This
readout is useful to verify the source correspondence. The alarm
itself is just two consecutive lows at site 0. The first missed
odd beat is the second of those lows. If a later command marks at
suffix group i, the lows begin at 660+20i.

## One-cell tests

On a copy with c=1, reverse site 2 at tick 405. The first packet,
the later operands at tick 525 and the second packet change to the
other b execution. The ten-site agreement at tick 454 also holds
for the edited copies. With b=c=1, reversing either site 1 or site
2 at tick 525 vetoes the immediate mark. The resulting eventual
alarm criterion is that of the corresponding mixed input with
the same w. With w empty, each veto suppresses the alarm forever.
None of these edits occurs in the ordinary simulations.

The transfer uses fixed masks from a search over common temporal
commands. Their values are in
[ForwardLoomTandem](../../../Rule30/ForwardLoomTandem.lean).
The 155-periodic western tail follows a patch of length
31·320 + 310(|w|+1). The installer does not run the tag program
or choose a response based on b and c together. It duplicates
each raw choice independently. The physical circuit was selected
for two stored choices, with unrestricted later inputs. This does
not establish a general queue of arbitrary depth or an alarm for
unrestricted cyclic tag programs.

## Checks

Import [ForwardLoomTandemCopies](../../../Rule30/ForwardLoomTandemCopies.lean)
for the Lean results in `Rule30.ForwardLoom.Tandem`. Main
declarations include `installed`, `common`, `cleared`, `writes`,
`adjacent`, `exact`, `pulse`, `intact`, `altered`, `both`,
`demonstration`, `arbitraryDelay` and `further`.

```sh
python -m research forward_loom_tandem 0000111
python -m unittest discover -s tests -p test_forward_loom_tandem.py
```

The finite replay checks all four ordinary rows and four
interventions against an independent tag execution. In the example
above, 11 marks at tick 526 and 00 at 740. The two mixed inputs
give four further writes each and never mark.
