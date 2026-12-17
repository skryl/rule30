# A counter writes into blank space and sends its answer back

Two launches differ at one literal input bit. A [Compass counter](../../compass/overview/README.md)
moves the bit 82 cells to the right every 820 ticks. After any chosen
number of rounds of the form 9q + 2, the bit controls a turn on a
[steering word](../../quick_library/steer_word/README.md). A [station at site zero](../../quick_library/steer_signal/README.md)
listens for the same time pattern from the first tick onward.

* Input zero eventually produces the pattern.
* Input one keeps the station silent forever.
* The two rows at the end of the counter run agree at **every site
  below the read address**. The first differing site can be arbitrarily
  far into the initially blank half-line.

[Lean proves this for every q](../../../Rule30/MotorEcho.lean), including the
common left phase, blank right tail and absence of early alarms. The
end of the counter run is chosen at encoding time. This is one return
from generated storage. It transports one bit over an unbounded family
of distances. It leaves open the repeated selection of independent
records on a single run of unknown duration.

## Replay

```sh
make orbit_fast
python3 -m research motor_echo 0 --full --edit
python3 -m research motor_echo 1 --full --edit
```

| q | Input site | Rounds | Read tick | Read site | First alarm completion on input zero |
|---:|---:|---:|---:|---:|---:|
| 0 | 99,229 | 2 | 1,640 | 99,393 | 342,512 |
| 1 | 502,484 | 11 | 9,020 | 503,386 | 1,734,703 |

The last column reports native replays. For q = 1 every launch cell
from 502,714 onward is zero. Initially the future read site is 672
cells beyond this boundary. The alarm uses just sites **0, 0, 0** at
ticks **u, u + 1, u + 11** with values **1, 0, 0**, for any u.

The optional `--edit` is a separate diagnostic. On the rejecting run,
change the single 1 at the read site to 0 at the read tick, preserving
the whole later marker and wake. Rule 30 now produces a positive alarm.
[The diagnostic proof](../../../Rule30/MotorEchoMarker.lean) works at every
valid count strictly above the threshold. The ordinary launches have
no intervention.

## What the counter does

A complete round moves the base 120 cells left. Commands are a finite
input word. Each round reads the complement of its command at base
minus one and the zero flag at base plus three. The next flag is the
XOR of the flag and the command. The magnitude follows this table.

| Command | From zero | From a positive count c |
|---:|---:|---:|
| 0 | 0 | c + 1 |
| 1 | 1 | 0 |

At a positive count c the first deviation from the period-101 stock
is a zero at base + 202c − 2. The [physical invariant](../../../Rule30/MotorEchoProfile.lean)
holds at every complete round of the return construction.

In the example above the input bit b selects initial count 1 + b. Both
cases start from the same [count-two record](../../../Rule30/MotorEchoInput.lean)
with cell 200 relative to the initial base set to b. Zero introduces
an earlier valid marker. All n = 9q + 2 commands are zero. Write I for
the absolute input site. [At checkpoint k](../../../Rule30/MotorEchoFamily.lean)
the value at I + 82k is b. The marker distance grew by 202k as the base
moved left 120k. Thus D = I + 82n holds b at tick S = 820n.

## Two choices of return circuit

Both circuits accept arbitrary finite command words. The choice is
made before launch.

* [Zero](../../../Rule30/MotorEchoZero.lean) works from every initial count.
  Seven leading cells and the first 14 cells of the record give the
  21-bit codes `89ee6` at zero and `8eae6` otherwise, in hexadecimal
  with the low bit first. Nine steps later the boundary supplies
  the zero test. The station reports exactly a final zero.
* [Delayed comparison](../../../Rule30/MotorEchoGate.lean) requires the final
  count m to be at least M = 9q + 3. The station reports exactly
  m = M. For larger counts the threshold site still contains the
  stock bit 1. At equality the marker supplies 0. The [comparison](../../../Rule30/MotorEchoRead.lean)
  permits any wake compatible with the final counter record. In the
  example m = M + b, so both launches satisfy the promise.

In the comparison, the physical site P just before the last base is
zero at tick S. It encodes a true command. The same ray is used for
the comparison. At tick S + t with t = 2020q + 670 the three sites
starting at P + t hold `1, 0, [M < m]`. The next Rule 30 update writes
`[M = m]` to P + t + 1. The [landing circuit](../landing/README.md)
places this bit into the steering word. Eleven ticks later a physical
direction bit nine sites to its left has the same value. No completion
of a further counter round is required or asserted.

## Preparation and verification

The [encoder](../../../Rule30/MotorEchoSeed.lean) puts the usable part of the
counter program and the record above one fixed ray. Below it a preimage
of the steering head and its period-137 plate uses just two neighboring
traces. [Those traces](../../../Rule30/MotorEchoClock.lean) are independent
of the starting count for all S initial ticks. The encoder uses a
reference count of zero. It then uses the stock clock for the last
comparison. The [quiet interval](../../../Rule30/MotorEchoAlarm.lean) follows
from a light cone on the same fixed left plate for every program.

```sh
lake build Rule30.MotorEcho
python3 -m unittest discover -s tests -p test_motor_echo.py
```

[Python](motor_echo.py) computes the inverse by propagating whole
ray timelines with prefix XOR. The [tests](../../../tests/python/motor/test_motor_echo.py)
compare this with the bytewise spatial inverse and exercise the
counter, equality promise, first difference, detector and diagnostic.
Without `--full` the native replay stops after the direction bit.
The replay horizon limits only the numerical check.
