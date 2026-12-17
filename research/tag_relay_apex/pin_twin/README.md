# Two writable operands five sites apart

A single Apex visit exposes **two independent cells** at sites
42,518 and 42,523 at tick 440,164. A fixed western program takes
the old pair and the actual pair at these sites to any chosen one
of sixteen output phases. It returns at site 0 at tick 542,105.
The command tape depends only on that table and the requested
continuation.

The [landing](../../../Rule30/TagRelayApexPinTwinLand.lean) starts with the
regular Cross message and a 13-tick key 450164. Among the resulting
31 known sites choose offsets 0 and 5. The four initial phases
7, 10, 8, 12 naturally present all four pairs in this order,
counting the first site as the low bit. Leaving or changing either
pin yields sixteen cases. The shared key 481359 and seventeen
spins of 431285 land these in sixteen different Holly Four shells.
The proof also checks all four assignments on each of the other
twelve initial phases. All cells east of the initial shell are free.

[Twin.independent](../../../Rule30/TagRelayApexPinTwin.lean) identifies the
exact changed sites. `Twin.result` gives the table output on any
replacement pair and `Twin.ordinary` gives the unedited orbit.
The second case uses the two bits actually generated from the
stored phase. Editing these sites is a comparison experiment.

## Two consecutive visits

[Bank](../../../Rule30/TagRelayApexPinTwinBank.lean) first enters a pair A.
Both sites of the next visit now present A. Enter any pair B at
this second visit. A shared second command can use A and B jointly.

* `Bank.retained` identifies the generated readback of A at tick
  982,269. Neither the starting phase nor any initial western
  command needs to depend on A or B.
* `Bank.recalled` displays all four bits simultaneously at tick
  1,084,872. Read sites −637, −629, −535 and −518 in order.
  The first two recover A and the next two recover B.
* `Bank.calculate` releases a further stationary program that uses
  the four-bit value as the input of any sixteen-state function.

The four bits are finite register storage. Without edits the
second pair equals the first in this example. The comparison
proves independent write and recovery, with arbitrary later
western programs, without supplying a source for four independent
new bits in the unedited orbit.

## Replay

```sh
lake build Rule30.TagRelayApexPinTwinBank
make orbit_fast preload_fast
APEX_PIN_FULL=1 python -m unittest discover -s tests -p 'test_tag_relay_apex_pin_twin.py'
python -m research tag_relay_apex_pin_twin 1 2 3
```

The [tests](../../../tests/python/tag_relay_apex/test_tag_relay_apex_pin_twin.py) cover all 64
landing cases. The full test also follows one continuous light cone
through two writes. It starts with pair 1, enters pair 2 and then
pair 3, and measures 0111 on the four taps.
