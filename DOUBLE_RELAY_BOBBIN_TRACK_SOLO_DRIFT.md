# Unannounced flight time and live delivery at one stationary site

A fixed station can receive the **actual emitted head bit** for every
command in any chosen finite interval. The installation moves farther
west to allow travel time. The observer has no advance notice of this
distance, of the interval, or of the initial tape. One extra raw bit per
command discloses the necessary timing information in time for the next
reading.

On the [eight-rule Script latch](DOUBLE_RELAY_BOBBIN_TRACK_LATCH.md) the
same listener keeps [Solo](DOUBLE_RELAY_BOBBIN_TRACK_SOLO.md)'s exact
verdict throughout the infinite run. Its first high arms it. It gives a
positive report iff the simulated two-counter machine halts, then reports
eventually once every forty commands. Every intermediate ordinary tick
is covered.

For any generated command within range, flip just the moving head cell
**at its earlier physical emission**. The first change at site 0 then
occurs precisely at that command's data reading. The earlier reports
survive, and all subsequent reports, including any report at that tick,
disappear. The first site-0 high and the timing bit for that command
remain unchanged. Recording may even start after the intervention, up
to and including the first high.

## Direct demonstration

Use the one-rule program that appends 1 and input 1. The station is
site 0 throughout. The extra distance is 32,832 cells, encoding the
independent timing word 1001. The full raw seed evolves for 33,320 ticks.

| Event | Tick | Site | Ordinary | With one edit |
|---|---:|---:|---:|---:|
| Moving read of generated command 2 | 32,769 | −545 | 0 | 1 |
| First high at station | 33,281 | 0 | 1 | 1 |
| Arrival of edited ray | 33,314 | 0 | decoded 1 | decoded 0 |

The moving head's physical polarity is inverted. The two stationary
sample offsets relative to the first high are (13,15), (20,22), (27,33)
and (38,39). The third pair disarms the changed listener. The tests also
run input 01 over all eight three-bit timing prefixes followed by 1.
The same generated data arrive with each timing choice.

```sh
python3 double_relay_bobbin_track_solo_drift.py
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_solo_drift.py
```

## The unsupplied timing word

For an arbitrary finite sequence of bits u, put

    d = sum u[i] · 8^i
    extra distance = P · d

where P is the panel period. Shift the original self-arming seed by this
many cells west. Its first high at site 0 now arrives that much later.
At release the moving clock's strobe age is the ordinary Queue launch
plus d. Use two samples on the same stationary column at each command n.
Both are scheduled relative to that first high using the usual header
offset g, regardless of d.

| Rank | Sample offset | Purpose |
|---|---|---|
| 3n | g + Diagonal.date p (3n) | Next timing bit |
| 3n+1 | g + Diagonal.date p (3n+1) | Data bit |

The register z of Solo already gives the input prefix consumed through
the previous command. A second integer r retains d modulo 8^n. At the
first sample compare against the prefix alone with delay r. The
unconsumed tape body is even, so only timing digit n affects the
comparison. Extend r by that digit. The second sample now has exactly
the calibration of the full displaced row. Higher timing digits have no
effect. This proves simultaneous recovery of an arbitrary side word and
the complete actual head sequence. The side word is timing metadata.
It does not decide the simulated outcome.

For a width bound m, desired last command h and maximum appendant length
L, append h + m + hL + 1 zeros and a final high to the timing word.
This places every emission up through command h before its stationary
reading. The same padding works for every input through width m. No
post-emission guarantee is made for the infinite tail. As in
[Sparse](DOUBLE_RELAY_BOBBIN_TRACK_RETRY_SPARSE.md), later readings can
anticipate the corresponding moving read. The site remains fixed and
the infinite verdict remains exact. The observer still uses external
clock calibration, growing arithmetic registers and selected dates.

In `Rule30.DoubleRelay.Bobbin.Track.Solo.Drift`, the timing and data
proofs are `reveal`, `loaded` and `timing`. See `causal`, `effect` and
`Fixed.transport` for all-tick causality and the physical edit. The
fixed interpreter endpoints are `Fixed.intrinsic`, `Fixed.machine`,
`Fixed.recurrent` and `Fixed.train`.
