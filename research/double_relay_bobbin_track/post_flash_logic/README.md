# Two Rule 30 gates with generated inputs

## One stationary column reads two children and their NOR

Start the [31-cell Data board](../post_flash_data/README.md)
with the four literal bits `a,!a,b,!b`. The tag table is `[1,0]`.
Only four initial cells vary. At site 2, find the first two consecutive
zeros and wait from the second zero.

| Wait | Absolute tick | Raw bit |
|---:|---:|---|
| 1,298 | 1,326 | First generated child |
| 2,774 | 2,802 | Second generated child |
| 4,651 | 4,679 | NOR of the children |

[DataLogic](../../../Rule30/DoubleRelayBobbinTrackPostFlashDataLogic.lean)
checks the last reading on all 16 trajectories. Each of the two
children can independently be inverted where the moving queue has
already generated it. If the interventions are `e,f`, the three
outputs are `a XOR e`, `b XOR f` and NOR of those two bits. The last
observation is on the same site. This does not prove that the two
earlier stationary observations mediate that observation.

On the four unedited trajectories, a high at the last reading means
the tape is empty after six commands. All four inputs eventually halt.
[Queue Veto Both](../../queue_veto/both/README.md) has a different source with
three nonhalting cases and an all-time detector. Here `Data.independent`
rules out any choice of a fixed finite XOR of initial sites, with or
without a final inversion, that already equals the NOR across the
four inputs. General nonlinear functions of the input are outside this
claim.

## A recurring three-input gate

On the [Wheel](../post_flash_wheel/README.md), let
the phase at the guard start be 93. West of it, use the same period-143
background. Place `01acb` on sites i−2 through i+2 in increasing order.
Every site farther east is free. The next two steps at i and i+1
are checked in [WheelLogic](../../../Rule30/DoubleRelayBobbinTrackPostFlashWheelLogic.lean).

* At tick 1 the two sites contain NOR(a,c) and a XOR (c OR b).
* At tick 2 site i contains their NOR, v = a AND (c OR b), in slot B.
* At tick 26 the input pins at i−13 through i−11 contain `!v,v,!v`.
  The low and high guard cells have also returned.

[WheelControl](../../../Rule30/DoubleRelayBobbinTrackPostFlashWheelControl.lean)
proves regeneration for all eight inputs and gives the same three-site
interface at every visit on the two [Bridge](../post_flash_twin/README.md)
inputs. At tick 465,778 + 26m, start the three pins at site 5−13m.
Writing q for the expected B output, the preceding pins hold
`q,!q,q`. Invert the third pin alone and the B output becomes zero
whether q was high or low. Every subsequent B visit now carries zero
on even returns and one on odd returns. This remains true when the
source singleton was flipped far earlier on its moving tap.
These visits reuse the same payload. The autonomous trajectory does
not receive a new queue letter at each return.

## Reproduce

```sh
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash_logic.py
make orbit_fast
python3 -m research double_relay_bobbin_track_post_flash_logic --full
```

The full replay checks the three incoming pins and both NOR inputs
then all four sockets over 32 rounds. It uses both Bridge inputs with
and without the source edit, and vetoes at contacts 0 and 7.
