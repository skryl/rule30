# Two computed destinations and a second sweep

Two free command cells supply an AND. A physical NAND selects which of
two arbitrary records changes. The next sweep reads the changed record,
and both records then recover their original values. The same operation
repeats every 4096 ticks. The very same command cells control a family
of scans at unbounded depths.

All dates below count ordinary Rule 30 ticks, with ray `j` at physical
site `t+j`. The initial right exterior is zero. The left exterior may
also be zero throughout these examples. No gates, edits or instructions
are supplied during a run.

```sh
make orbit_fast
python3 -m research watch_head_route --level 9
python3 -m unittest discover -s tests -p 'test_watch_head_route.py'
```

## Two physical records

Put `1ab` at rays 0, 1 and 2 and zeros everywhere to the right and on
rays −26 through −1. Put arbitrary bits on all lower rays. The first
six have these names.

| Ray | −32 | −31 | −30 | −29 | −28 | −27 |
| --- | --- | --- | --- | --- | --- | --- |
| Register | U | V | W | Z | S | Y |

Write `g = a AND b`. At tick 15 site −10 holds `NOT g`. After 2048
ticks the command and gap are restored. Only the selected data bit
has changed among Y and Z.

| Command | Selected record | Y after one sweep | Z after one sweep | S after one sweep |
| --- | --- | --- | --- | --- |
| 00, 01, 10 | Z | Y | NOT Z | S |
| 11 | Y | NOT Y | Z | NOT S |

Set S to 1 initially. Call the values after this first sweep Y₁, Z₁,
W₁ and V₁. At tick 2063, 15 ticks into the second sweep, ray −29
holds a read P of the just-written record. Its polarity can include
the other intact record. A scratch register responds as follows.

| g | P | Scratch after the second sweep |
| --- | --- | --- |
| 0 | NOT Z₁ | V₁ XOR W₁ XOR Y₁ XOR P on ray −31 |
| 1 | (NOT Y₁) XOR Z₁ | W₁ XOR P on ray −30 |

At tick 4096 both original records, S and all higher rays have returned.
If W starts at 1 in the low command, the following simple accumulator
law holds every two sweeps, including after earlier uses of the output.

| g | Destination | Value after the two sweeps |
| --- | --- | --- |
| 0 | U | U XOR Z₁ |
| 1 | W | W XOR Y₁ |

The low command also allows an independent read selection. For
arbitrary S and W the two sweeps restore **every ray above U** and
leave `U XOR W XOR (if S then Z else Y)` in U. Other rays below U
can change. These statements describe values at sweep boundaries.

Two separate diagnostics establish physical dependence.

* Flipping only the computed NAND at tick 15 exchanges the effects on
  Y and Z at tick 2048, for all command and register choices. The
  edited controller need not return.
* With S initially 1, flipping only the written record at tick 2048
  reverses both P and the indicated scratch result at tick 4096. This
  test concerns V in the low command. The accumulator law for U there
  is an equality in the ordinary orbit. It does not require U to change
  under that edit.

The [parallel kernel check](../../../Rule30/WatchHeadRoutePair.lean) covers the
seven upper inputs in 128 lanes and both U values. The
[physical embedding](../../../Rule30/WatchHeadRouteWrite.lean) proves the scan
interface, state transition and selector diagnostic.
[Consumption](../../../Rule30/WatchHeadRouteUse.lean) and
[recurrence](../../../Rule30/WatchHeadRouteRound.lean) prove the two-sweep
laws. In particular `Rule30.HeadRoute.Pair.Config.repeat` quantifies
over every round of one orbit. The [native replay](watch_head_route.py)
checks all 256 register and command settings and both diagnostics.

## Unbounded scans with the same command

The record bank above uses a particular level of a more general
construction. Start with just `1ab` on a blank line. For level i let
L be 2 raised to the power i+1. Let D be the distance to the nearest
one strictly left of ray 0 after L ticks of the isolated single-one
source, minus two. These D values increase strictly and exceed i.
On the new three-cell source the first hit of the
[nearest-one scan](../contact/README.md) at every odd multiple of L
is at distance D for the high command and D+2 for the low command.
This holds simultaneously for all levels.

Choose any one level and allow arbitrary data at ray −D and below.
The scan reads the old bit at −D. A short time later the same ray holds
the old bit XOR g. This happens within seven ticks of first contact.
The entire upper controller returns after L ticks and the next scan
reads that written value. Intermediate values can change. For D at
least 17 the physical NAND at tick 5, site −2 participates in the
early write. On a diagnostic copy changing that NAND flips the early
write. A separate edit of just the early write flips the next read.

Now leave ray −D clear and put the first free bit deeper, at −K.
For the high command K is the next level's D. For the low command
K is D+2. The early write at −D now produces g. At tick L a scan
stops at −D if that result was 1 and reaches −K if it was 0.
The first subsequent two-tick launch to reach −K occurs exactly at
2L in the former case and L in the latter. Each such visit complements
the deep bit and the next visit reads the result. At tick 2L the net
effect on that bit is XOR g.

Some levels give identical physical addresses under both commands.

| i | D | K | L | First deep return when g = 1 |
| --- | --- | --- | --- | --- |
| 3 | 5 | 7 | 16 | 32 |
| 8 | 23 | 25 | 512 | 1024 |
| 9 | 25 | 27 | 1024 | 2048 |

The last line gives the Y interface of the two-record example.
At the other extreme, an unbounded counter can start at the deep slot.
To encode count n take the three-cell source after n+1 deep periods
and translate back into the ray coordinates. This gives a finite
initial patch. The [counter proof](../../../Rule30/WatchHeadRouteCount.lean)
decodes n at arbitrary precision, tracks the carry and shows that 2L
ticks advance this code by one or two according to g. The slot locations
and decoder incorporate the choice of starting level.

The [source identities](../../../Rule30/WatchHeadRoute.lean) reduce the low
command to the isolated source on negative rays and the high command
to its shifted next phase. The [return](../../../Rule30/WatchHeadRouteLive.lean),
[edge timing](../../../Rule30/WatchHeadRouteTime.lean),
[write](../../../Rule30/WatchHeadRouteGate.lean),
[schedule](../../../Rule30/WatchHeadRouteSwitch.lean),
[common addresses](../../../Rule30/WatchHeadRouteCommon.lean),
[gate dependence](../../../Rule30/WatchHeadRouteSignal.lean) and
[combined result](../../../Rule30/WatchHeadRouteBank.lean) apply these identities
on arbitrary lower data.

## Limit

The command regenerates with the same operands. The two data records
recover their initial values at each full round. The independent
unbounded counter has a fixed choice of starting level. An operation
that uses fresh results to change later addresses while retaining
independent arbitrary records at unbounded depths is still open.
