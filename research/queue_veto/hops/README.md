# Two repairs with an arbitrary continuation

The [two-hop supply](../../../Rule30/MovingLinkSupply.lean) prepares an initially
incomplete link twice, once per 53 ticks. These bounds specify exactly
how much of the initial row the operation needs.

| Control | Cells prescribed east of station d | Guarantee |
| --- | ---: | --- |
| High | 151 | First `01` at `d,d+1` on tick 429 |
| Low | 117 | Both repairs and a closed quiet state at `d+82` on tick 106 |

Use phase 11 through station `d`. Take the indicated number of low bits
of `0x5b81c8393ac16c9614be5927af46e5e17e22f16`, low bit first starting
at `d+1`. Set site `d+102` to the chosen control. All cells farther east
are free. For a common width of 151 the preparations can differ by just
that one cell.

A station forms at `d+41` by tick 53 and a second at `d+82` by tick
106 on either control. On high, the second station launches the return
packet at tick 171. The first station receives it on tick 300 and the
original station on tick 429. Every additional station 41 cells farther
west waits 129 more ticks. The [one-column detector](../contact/README.md)
first signals at `d` on tick 430. Low keeps the original station and all
western stations quiet forever.

At tick 106 on the high orbit, changing only site `d+89` from zero to
one enters a closed quiet state at `d+82`. This is a diagnostic edit.
Both ordinary outcomes use only unmodified Rule 30.

## Smaller widths

Two zero-tailed witnesses show why the bounds in the table are sharp.

* High with 150 prescribed bits permits
  `0xf81c8393ac16e9614be5927af46e5e17e22f16`. It has no report through
  tick 429.
* Low with 116 bits permits `0x7c16c9614be5927af46e5e17e22f16`. The
  repaired medium at `d+82` is already wrong at tick 106. The lower
  bound here concerns the specified closed state. It leaves open whether
  a shorter preparation could ensure eventual silence in some other way.

The kernel checks the compressed [bands](../../../Rule30/QueueVetoBand.lean)
on every step, including both values of the next unknown eastern cell.
The [high](../../../Rule30/QueueVetoCourse.lean) and [low](../../../Rule30/QueueVetoCalm.lean)
proofs cover every continuation. The [detector and veto](../../../Rule30/QueueVetoHops.lean)
connect them to actual cell readings.

This leaves 118 more cells unconstrained than the original 269-cell
supply. A universal construction still needs a supply renewed by the
computation itself, with no fixed bound on the number of decisions.

```sh
lake build Rule30.QueueVetoHops
python3 -m unittest discover -s tests -p 'test_queue_veto_hops.py'
```
