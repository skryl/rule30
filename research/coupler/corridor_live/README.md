# A growing Flare corridor on every Bobbin X/Y input

Use the [five-rule Bobbin program](../../forward_loom_bobbin/fifo/README.md).
Encode any finite word u by replacing zero with X = 01000 and one
with Y = 00100, then append one zero. A single ordinary Rule 30
installation carries this moving Queue and an initially short
[Flare corridor](../corridor/README.md). As the generated records
are consumed, the western region gains fresh entrances. There is
no preset last command, key opening or computed answer in the code.

The physical result is a period of **guaranteed neutral growth**
through three sweeps, including consumption of the generated
prefix-count output. The later alarm on these rows has no proved
connection to exhaustion. In particular this result does not give
an all-time false-positive exclusion.

## What depends on the input

For n = |u| let P = 2⁷⁴ be the ordinary Queue strobe period. Set

    D = P · 2^(60n+3)     K = 45n+3.

The [installation](../../../Rule30/CouplerCorridorBobbin.lean) places the
standard moving Queue with its tap K on ray c+t of the corridor.
Its entire eastern half, including the program header, is retained
for all time. Its western part is fitted by the same inverse
recurrence for every input, preserving the profile-2 boundary
through T = 33D+2 ticks. The strip can vary with the input because
it depends on that retained ray. Only the size n sets D, T, K and
the physical origin. The two exterior periods are fixed. The
modified Queue clock still supports all later commands and
determines each move from the physical row.

## What happens before any route can terminate

1. [Two sweeps](../../../Rule30/CouplerCorridorSweep.lean) produce a new
   tape at command 10n+1. X contributes one zero, Y contributes
   01000. The positions of its ones modulo five are exactly the
   count of earlier X records plus two, in input order.
2. A [third sweep](../../../Rule30/CouplerCorridorThird.lean) consumes
   every one of these generated symbols. At the end the tape is
   the concatenation of the actual appendants indexed by those
   residues. This happens by tick D, including the case of an
   empty result. For all X the queue is then empty.
3. On command i the [physical sample](../../../Rule30/CouplerCorridorWrite.lean)
   is taken 3P · 2^(3i) ticks after its launch, on moving ray
   tap(3i+1). It equals the literal generated bit and occurs no
   later than the next launch. On a high it is strictly earlier.
   The next tape appends the production selected by that bit.
4. The same raw bit [recurs](../../../Rule30/CouplerCorridorEcho.lean)
   every P · 2^(3i+2) ticks on its moving ray forever. At least
   2^(15n) additional copies of every such bit have occurred by
   tick 2D. Locating these samples uses the moving observer.
5. The [fixed clock](../../../Rule30/CouplerCorridorLive.lean) at site 2
   retains its 11-tick heartbeat through 2D. No key or alarm has
   appeared. At site 9+65D a full resting entrance is present
   at tick 145D, although its western wall initially failed at
   43 or 51. Every candidate route of 5D or fewer links remains
   neutral on every visit used by Rise. Any first non-neutral
   landing must occur later than all three sweeps and the stated
   copies.

The open task is to turn a live copy into a westbound release when
appropriate. The copy rays currently move east faster than the
entrances. This construction neither reconnects them nor proves
the installation neutral indefinitely.

## Reproduction

```sh
lake build Rule30.CouplerCorridorLive
python -m research coupler_corridor_live 011
python -m unittest discover -s tests -p test_coupler_corridor_live.py
```

The script compares the source rules and integer timing laws.
Tests include every bit word through length seven. Even at n = 0
the preparation parameter is 2⁷⁷. No full-width native orbit replay
is claimed for these installations. The raw replay in the corridor
note checks smaller examples with unrestricted test payloads.
