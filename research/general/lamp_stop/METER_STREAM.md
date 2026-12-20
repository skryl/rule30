# Repeated sign comparisons on the signed register

The [signed register](METER.md) now accepts an extra command `?`.
Every occurrence tests the **current** integer, after all previous
commands. The result appears as a physical bit on a fixed column for
that command. It controls the very next hop and affects all downstream
timing. The last stationary detector still fires if and only if the
bank supplied a value and the final signed integer is positive.

[Stream.comparison](../../../Rule30/LampStopOctaveMeterStreamBank.lean)
covers any split of the same program before and after one `?`. There
is no bound on how many tests can be installed. Every execution uses
one finite program, a finite bank and fixed periodic backgrounds.

| Integer Z at this test | First 17-cell mark at the station | Bit | Next hop |
|---|---|---:|---|
| Positive | Low | 0 | 905 ticks, 289 sites west |
| Zero or negative | High | 1 | 871 ticks, 323 sites west |

For nonnegative data the test bit is exactly the zero flag. Negative
values are legal. A reader checking both marks at the station needs the
first match, but no calculation of Z or selection of a sampling time.
The infinite absence theorem is for the final 536-cell alarm. There is
no all-time uniqueness claim for the 17-cell marks.

## What the sign actually controls

The [comparison plate](../../../Rule30/LampStopOctaveMeterGate.lean)
is a sequence of ordinary unary operations and bare reads. Let g be the
input capacity B plus the program length plus one, and let L = 46g + 1.

* The entrance clears the controller. Each of L cycles then travels
  3,060 sites west in 9,294 ticks. The last cycle raises the controller.
* A neutral field follows. Its g groups each travel another 3,060 sites
  in 8,880 ticks, preserving the high bit.
* A final rail has L cycles. While high it advances 3,128 sites per cycle
  in 9,226 ticks.

The entering position already contains a displacement of −3060Z.
For Z > 0 the pulse reaches the station after L − Z cycles on the
low rail. For Z = 0 it reaches the station at the turn. For Z < 0
it reaches that same site after −Z neutral groups. This gives the bit
in the table without moving the observation site when the data change.

On the ordinary orbit both routes reach the next command with the
controller high. They retain the signed integer. Thus `?` supports a
physical comparison and a data-dependent next hop. The next full
command still comes from the installed stream. The construction
does not yet implement a persistent branch on the sign of Z.

The [one-cell diagnostic](../../../Rule30/LampStopOctaveMeterStreamCausal.lean)
changes only the sign at the station after generation. This has three
verified effects.

1. The opposite hop is taken.
2. The following command receives low instead of high. Its arrival is
   delayed by 68(L − max(0,Z)) ticks.
3. Even if the ordinary outcome was positive, the final detector stays
   silent forever. The delay exceeds the best possible remaining
   speed-up, so the receiver's checkerboard closes first.

This intervention is a test of causality. The unmodified run requires
no writing after initialization.

## Replay

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.octave_meter_stream 1 1 '?'
python -m research.general.lamp_stop.octave_meter_stream 1 1 '?' --flip 0
python -m unittest discover -s tests/python/general -p 'test_lamp_stop_meter*.py'
```

The native runner samples the sign, immediate hop, next command and
terminal word. `--scan` also checks the alarm's low suffix every tick
through the predicted match or cutoff plus eight. The one-test replay
requires more than 2.6 million ticks. The fast unit tests check the
layout, timing and short receiver runs.

On AVX-512 the first example gave a low sign bit at site 454,393 on
tick 1,287,556. The next hop took 905 ticks and the alarm fired on tick
2,627,406. Changing that one bit cut the hop to 871 ticks but delayed
the next whole command by 9,384 ticks. The alarm remained silent. With
payload zero, the first mark at the same site was high at tick 1,299,910.

In a longer run, `1 0 '?1?'` first reported zero at tick 2,154,958. The
intervening command set the control bit and incremented the register.
The second test reported positive at tick 7,306,008 and the detector
fired at tick 9,530,170.

For a comparison which leaves a lasting branch but consumes the old
integer, see [timeout and recharge](TIMEOUT.md).
