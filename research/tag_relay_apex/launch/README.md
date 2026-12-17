# Sixteen launches with the eastern side free

Start with any phase of the [moving sixteen-state register](../../hidden_tile/holly_sixteen/README.md).
Its leftmost site is zero. Only the original 27 to 38 sites of
the phase code are needed. **Every cell farther east is free.**

At tick **662** read sites **−637, −629, −535, −518** in that
order, low bit first. These four cells distinguish all sixteen
initial phases. One additional site, **−641**, reads high precisely
for phase 14.

| Phase | Four readings | Phase | Four readings |
| ---: | :---: | ---: | :---: |
| 0 | 0010 | 8 | 1011 |
| 1 | 1100 | 9 | 1000 |
| 2 | 1001 | 10 | 0110 |
| 3 | 0001 | 11 | 0100 |
| 4 | 0011 | 12 | 0000 |
| 5 | 1101 | 13 | 1111 |
| 6 | 1010 | 14 | 0101 |
| 7 | 0111 | 15 | 1110 |

## Common control

Place the 27-bit command `0x4da5266` at sites −27 through −1,
least significant bit first. At each time t from 0 through 21
the two bits at sites t−27 and t−26 are the pair numbered t
in `0xccccdb00ce6`, starting at its low end. This is independent
of the phase. It allows a single western continuation for all inputs.

After 22 ticks a known packet of at least 23 sites begins at −5.
At this time it has 1,280 zeros immediately to its west. After 640
further ticks there are 400 known sites starting at −645. Every
phase also leaves the same prescribed continuation west of −645.
The function `load(target)` in the [replay](tag_relay_apex_launch.py)
constructs the necessary initial western cells for any requested
finite continuation. It returns 1,307 cells plus the target length.

The [prefix proof](../../../Rule30/TagRelayApexClimb.lean) uses certified
one- and three-tick transitions. The [launch theorem](../../../Rule30/TagRelayApexLaunch.lean)
restores an arbitrary western half-line, and the [four-cell proof](../../../Rule30/TagRelayApexRead.lean)
checks every input. This stage alone gives a timed reading.
Returning the full set of states to the start and monitoring a
stationary column throughout that return are separate problems.

```sh
python3 -m research tag_relay_apex_launch --right 1101101
python3 -m unittest tests.python.tag_relay_apex.test_tag_relay_apex_launch
lake build Rule30.TagRelayApexRead
```
