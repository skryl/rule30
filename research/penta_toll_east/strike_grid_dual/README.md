# Two live answers in one packet

[Dual.twoLive](../../../Rule30/PentaTollEastStrikeGridFifoDualControl.lean)
gives two raw eastern pickups, with the second opportunity selected
by the first answer. Both values coexist in one physical packet.
The next slot contains the result of any of the sixteen Boolean
functions of the pair. A high result renews the trigger pair for
another visit. A low result must leave the queue before the fixed
spatial detector can report.

## Clock

Let `p` be the original input, `w` a prescribed intervening block,
`n = w.length`, `B = 524288` and `k = p.length + (n+5)*j` on visit
`j` starting at zero. A slot number `s` refers to boundary tick
`B*s`. A raw pickup in that slot means site 168 at `B*s + 69108`.

| Slot | Physical operation on a live visit |
| --- | --- |
| `k` | The generated pair initiates the write. The first pickup is `a`. |
| `k+i+1` for `0 ≤ i < n` | Site 7 presents `w[i]` and site 3 retains `a`. |
| `k+n+1` | If `a = 0`, store the early pickup as `b`. |
| `k+n+2` | If `a = 1`, store the late pickup as `b`. Otherwise preserve the early value. |
| `k+n+3` | Sites 7 and 3 hold `a` and `b` simultaneously. Evaluate the selected table. |
| `k+n+4` | The singleton at site 7 is the table result. Site 5 marks its presence. |
| `k+n+5` | Begin the next visit on `11` or enter the empty state. |

The same western schedule executes both pickup opportunities.
[Dual.chosen](../../../Rule30/PentaTollEastStrikeGridFifoDualLaw.lean)
proves that the second bit comes from slot `k+n+1+a`, with
`a` interpreted as 0 or 1. A repeatable, finite control supplies
the intervening block. An optional gate can complement or force the
first bit. For `Admission.allow` both bits above are direct samples
of the unedited row. Their independence is not assumed or proved.

## The full gate

The [five-packet code](../strike_grid_block/README.md)
stores all four possible pairs and an empty case. An ordinary
Station card addresses only four states. [Dual.slotMap](../../../Rule30/PentaTollEastStrikeGridFifoDualGate.lean)
proves the previously omitted fifth case by following its physical
header through the same card. The three available modes let the
writer choose which two pairs share their answer.

| Mode | Pair inputs with a common exit |
| --- | --- |
| report | `00` and `10` |
| low | `00` and `01` |
| high | `01` and `10` |

At least two of those three inputs give the same Boolean result.
Selecting the corresponding mode therefore implements every truth
table, still reserving a separate exit for empty. Mask bit `2*a+b`
is the requested result. For example, mask 6 computes XOR.

## Late detection

[Dual.strict](../../../Rule30/PentaTollEastStrikeGridFifoDual.lean) gives a
complete description of every raw tick. A spatial plate fires only
at `B*s+69537` with `s ≥ p.length`. It does so iff the original
input had no high or some earlier visit returned a low result and
completed its singleton removal by slot `s`. Reports then repeat
every slot forever. No report occurs during an enabled write, either
pickup opportunity, table evaluation or removal of the last singleton.
[Dual.listener](../../../Rule30/PentaTollEastStrikeGridFifoDualControl.lean)
proves that any late observer may discard all prior history.

The [stationary 18-sample test](../../../Rule30/PentaTollEastStrikeGridFifoDual.lean)
and the predetermined one-site path with blank east observe the same
empty slots. The prefix after the original first bit, the prescribed
block and the truth table are in the western program. The proof
establishes bounded live storage with arbitrary programmed delays.

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_dual 1 --mask 6
python -m research penta_toll_east_strike_grid_dual 1 --gate 10 --mask 9
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_dual -v
```

The [replay](penta_toll_east_strike_grid_dual.py) checks raw packets,
pin, plate and next packet. The [tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_dual.py)
exercise each mode, all sixteen masks, and all eight choices of the
retained bit and early and late values at the route level.

For the first replay, the live first bit is 0. The early opportunity
reads 1 and the late opportunity reads 0. Packet 2 holds `01`,
and XOR restores the pair. In the second replay the complemented
first bit is 1. The early opportunity reads 0 and the late one 1.
Packet 1 holds `11`, and equality restores the pair.

The [recurrent relay](../strike_grid_relay/README.md) uses the
table result as the next stored operand and read selector. It also
allows stop as a separate result on any of the four input pairs.
