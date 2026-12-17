# A whole-column test for any sixteen-state program

Run the [Bridge](../bridge/README.md) compiler twice with one
sequence of transition tables and two initial labels. Watch site −884
at **every** tick on each orbit. The readings differ precisely at

```
t = 541678 n + 2115
```

when exactly one label is 5 after n transitions. At that tick each
reading is the corresponding phase-five bit. The rest of the column
may contain ordinary highs. The two orbits agree there, including
through the long moving section, the end of a command and the start
of its successor. The comparison requires the same western program.
The two eastern tails are free beyond their respective input words.

## Proof

1. [Protected side](../../../Rule30/TagRelayApexBridgeColumn.lean) carries
   equality up to the two guard cells on the moving rail. For any
   installed receiver at distance n ≥ 148, this gives the sensor
   comparison through tick 2162 + 11n. For Cross, an identical western
   continuation then covers the 170 ticks of landing by a light cone.
2. [Moving store](../../../Rule30/TagRelayApexBridgeMoving.lean) follows the
   instantaneous position of the Four register. The longest key takes
   514 ticks. A long spin splits into 13-tick steps. The store moves
   west and finishes at site 170, with room for the 443-tick lift.
3. [Bridge.audible](../../../Rule30/TagRelayApexBridgeEcho.lean) applies to
   **every** moving script. `Bridge.audibleCompile` specializes it to
   each compiled table. `Bridge.trace` and `Bridge.quiet` cover arbitrary
   infinite sequences, including noninvertible transitions.
4. [Finite programs](../../../Rule30/TagRelayApexBridgeEchoFinite.lean) on fixed
   exterior backgrounds include n = 0 and n = program length. The
   columns agree forever after the last potential difference. The
   segment theorem justifies a short replay through 2,421 background
   ticks after release.

On the same pair of infinite runs, a [rolling word](../beacon_long/README.md)
beginning at tick s occurs on exactly one run iff the sensor bits
differ at s + 6. A [horizontal marker](../stamp/README.md) at s
distinguishes them iff the sensor bits differ at s + 2115.
[Both equivalences](../../../Rule30/TagRelayApexBridgeEchoRead.lean) hold for
every s. The rolling word is recognized after the full window arrives.
The sensor comparison uses two trajectories. It supplies a reference
trace for experiments with packet loss.

## Physical replay

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_bridge_echo
python3 -m unittest tests.python.tag_relay_apex.test_tag_relay_apex_bridge_echo
```

The default example compares initial labels 1 and 0 under
`f(i) = (i² + 3i + 1) mod 16`. They return as 5 and 1. Among 563,355
ordinary ticks there is a single difference at tick **543793**,
in the terminal read. A second test chains four unequal-duration
scripts from 5 and 3. It finds disagreements only at 2115 and 93456
among 111,986 readings per orbit.
