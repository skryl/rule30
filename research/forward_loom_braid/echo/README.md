# Echo recovers a result after a moving register reset

Echo writes one gate result at site 45, resets the moving register, then
recovers the result **at site 45 again**. Both a change to the original
write and a change to the later recovery affect the stationary writer.
There is no simulator intervention on an ordinary run.

The initial row carries three independently selectable bits. Sites 55
and 47 contain A and B. Site 3 selects a further command bit S. For a
fixed finite writer continuation `w`, all other cells are common. The
west is a patch of length `1860 + 310 (|w| + 1)` on a 155-periodic
background. The eastern patch ends at site 59, followed by zeros.

## What the raw cells do

| Tick | Observation |
| ---: | --- |
| 0 | The first Braid packet starts at site 47 with latch A and pin B. |
| 12 | The latch at site 45 is `D = (NOT A) AND B`. The packet now starts at 37. |
| 13 | Site 45 is 1 on all four inputs. |
| 15 | Site 45 is 0 on all four inputs. |
| 24 | The moving latch at site 35 is always 1, and the pin at site 27 is S. Site 45 has recovered D. |
| 120 | The stationary writer is ready with selected bit `D OR S`. |
| 124 | The writer at site 2 contains the complement of that bit. Site 0 carries the incoming command. |
| 140 | The first 20-tick frame is complete. An enabled occupied command writes 0001. |

The complete trace at 45 from ticks 12 through 24 is
`0110000011010` for zero and `1100010100001` for one. The recovery
occurs outside the entire live nine-cell packet. It leaves a physically
readable difference even when the two live packets agree in every cell.

In the continuation with `2m` zeros then `n` ones, a selected one gives
the first two lows at site 0 at ticks `140 + 40m` and `141 + 40m`.
A zero keeps all odd pulses high forever and writes `n + 1` words,
including the last implicit occupied command. Earlier gates need no
special startup exemption.

## What the interventions establish

Hold S at zero. Change the bit at site 45 at tick 12. Its later recovery
at tick 24 reverses while the entire moving packet at tick 24 remains
unchanged. Instead, change only site 45 at tick 24. This reverses the
stationary writer decision as well. At tick 24 the two separate pins at
45 and 27 can be changed independently. All four settings give the OR
of their two values, with every other cell held fixed.

The stronger two-pin interpretation is specific to S = 0. When S = 1,
changing site 27 to zero at tick 24 does not cancel the earlier command.
Writing `u` for the first site-45 flip and `v,p` for flips at 45,27 at
tick 24, the full checked formula is
`(D XOR u XOR v) OR S OR p`. The nominal result uses all three flip
flags set to zero. These interventions diagnose causality. They are
not additional inputs available to an autonomous computation.

As in [Intake](../intake/README.md), the comparison source
is a marked cyclic tag computation with an abstract 63-group prefix.
The physical detector reports issue of 11. The construction demonstrates
one return across one reset. It does not show that the writer can
address another stored result after an unbounded delay or repeat this
feedback indefinitely. Universality and the intrinsic empty-queue
signal remain open.

## Verify

```sh
python -m research forward_loom_braid_echo 0000111
python -m unittest discover -s tests -p test_forward_loom_braid_echo.py
lake build Rule30.ForwardLoomBraidEchoWriter
```

The default run yields a gap at 220. Each single flip at site 45 leads
to four 0001 writes. Adding a flip at 27 to the late change restores
the alarm. The orbit is sampled before any source comparison.

The Lean modules are in `Rule30.ForwardLoom.Braid.Echo`.

- [Echo](../../../Rule30/ForwardLoomBraidEcho.lean) checks all 64 combinations.
- [Install](../../../Rule30/ForwardLoomBraidEchoInstall.lean) proves the common
  wall, the three transfers and both single-site edits.
- [Gates](../../../Rule30/ForwardLoomBraidEchoGates.lean) certifies both command
  tables and locates their full physical words.
- [Return](../../../Rule30/ForwardLoomBraidEchoReturn.lean) proves the complete
  13-tick column, the reset and recovery.
- [Alarm](../../../Rule30/ForwardLoomBraidEchoAlarm.lean) proves the two-low
  equivalence and pulse behavior from startup.
- [Writer](../../../Rule30/ForwardLoomBraidEchoWriter.lean) proves further raw
  contacts and writes, and the two-pin control experiment.
