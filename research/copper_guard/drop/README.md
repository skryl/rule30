# Where the earlier Siren signals stop

On the [later-copy installation](../retry/README.md), each
earlier `0110` head sends a bit at least one site west. **Every
one of those bits loses its fastest westward path at a physical
blocking high. The later successful signal crosses each of those
same sites after the loss.** All statements use the same ordinary
Rule 30 orbit for each chosen n.

The fastest path here moves one site west per tick. A slower path
can still carry information. In fact, the successful transmission
itself loses the fastest route after exactly eight steps.

## The physical test

Start with `010` on the two-phase marked program `(ε, 01)`.
The one that triggers the Siren routine is generated at runtime.
The first scheduled reception is at compiled command `28 + 8n`,
at ordinary time T. There are `2 + 2n` earlier complete flag heads.
Every one has the following properties.

1. During the leading-zero command a tap holding the head has an
   open western neighbor. The tap's voltage is the actual bit up
   to an offset-dependent polarity independent of the remaining
   tape. Its half-period guarantees a high during the command.
   A high either has a low neighbor on its west or creates one
   at the very next tick in the moving frame.
2. At an open tick s the raw voltage affects the cell immediately
   west in one step. Compare with a separate row differing only at
   the emitting cell. The two advancing edges differ for at least
   one step. At the first lost step both encounter a high center
   cell. The Rule 30 update `left XOR (center OR right)` then
   ignores the incoming bit from the east. The two edges agree
   there and forever afterward on that fastest diagonal.
3. At the exact blocking site a later difference arrives. This
   second comparison reverses only the successful contact at T.
   The unedited run reports, while the comparison stays silent.
   If that site never changed, all cells farther west would still
   agree when the station reports. The proof places the crossing
   strictly after the early loss and strictly after the fastest
   possible arrival from the successful contact.

The diagnostic flips establish causal dependence. Neither is part
of the ordinary execution. The proof does not require an observer
to arm the receiver at the calculated opening.

## The protected time interval

The direct path from every earlier opening would reach zero by
44T. But every site at or west of 41 agrees with the ordinary
evolution through **123T**, even if an arbitrary eastern part of
the row is replaced in a comparison run. This also holds for many
simultaneous errors. At every tick through T, the cells at and
east of `41(T+1) − T` may be replaced arbitrarily, followed by
ordinary Rule 30 from T onward.

The proof uses the speed-one light cone up to T. On the surviving
western half-line it takes `20 + 13 floor(T/260)` links back from
the sender to a phase-11 boundary. The [Canal frontier
bound](../../../Rule30/WatchHeadCanalFrontierLimit.lean) then protects a
further 129 ticks per remaining link.

The guarantee for these arbitrary errors ends at 123T. It does
not assert that a later report survives such errors. On the
unedited trajectory the first stationary `01` occurs at
`130T + 201`. The unmarked control `0100` runs forever in
silence. By the [packet chain theorem](../../coupler/copy_chain/README.md)
no complete Canal packet exists anywhere on either run before
T + 72. The earlier losses occur before complete packet emission.
The unknown-time reception problem remains open.

## Checks

| Modules | Results |
| --- | --- |
| [Drop](../../../Rule30/CopperGuardDrop.lean), [Wall](../../../Rule30/CopperGuardDropWall.lean), [Geometry](../../../Rule30/CopperGuardDropGeometry.lean) | First loss, protected western half-line, physical distance bounds |
| [Open](../../../Rule30/CopperGuardDropOpen.lean), [Arrival](../../../Rule30/CopperGuardDropArrival.lean), [Code](../../../Rule30/CopperGuardDropCode.lean) | Westward coupling inside the pop, loss on the actual row, polarity |
| [Noise](../../../Rule30/CopperGuardDropNoise.lean), [Result](../../../Rule30/CopperGuardDropResult.lean) | Multiple diagnostic errors and the live earlier visits |
| [Late](../../../Rule30/CopperGuardDropLate.lean), [Gap](../../../Rule30/CopperGuardDropGap.lean), [Cross](../../../Rule30/CopperGuardDropCross.lean) | The eight-step edge and later causal crossing |
| [Recover](../../../Rule30/CopperGuardDropRecover.lean), [Road](../../../Rule30/CopperGuardDropRoad.lean) | Same-site recovery and exact packet trajectory |

```sh
lake build Rule30.CopperGuardDropRoad
make orbit_fast
python3 -m research copper_guard_drop
python3 -m unittest discover -s tests -p test_copper_guard_drop.py
```

The finite checks enumerate 4,096 twelve-bit western contexts.
In a separate AVX-512 replay with two links, the fastest edge
first disappears on tick 9. The slower signal changes all 103
tested intermediate sites before delivery on tick 330. These
shortened checks do not replay the full installation.
