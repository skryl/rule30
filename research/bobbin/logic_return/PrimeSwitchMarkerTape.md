# Repeated conditional writes with all unread operands preserved

A fixed five-cell packet suffices for any **finite** list of independently
chosen operand pairs. At every step the physical control is the value
computed by the preceding steps. All unconsumed operands and their padding
return on the same eastward rays. The price is very large variable spacing.

## What the program does

The register starts as one bit `c`. Each pair `(x,y)` replaces the register
with `y XOR (c AND NOT x)`. The machine toggles the destination's initial
value `y` exactly when the incoming control is 1 and the selector is 0.
The result goes to the next packet. On inputs with every `x = 0`, this
computes the parity of the initial register and all data bits.

The compiler needs the list length and the raw pairs. It never runs the
logical recurrence or inserts its intermediate results. Varying `c` changes
only one site. Both exteriors can be fixed blanks, or any common periodic
backgrounds.

## Physical layout

Number initial cells from east to west, starting at zero. Put the
[travelling control](PrimeSwitchMarker.md) at offsets 0 through 3.
A packet reached at tick `t` occupies initial offsets `2t−1` through
`2t+3`, in this order.

```
x, y, x XOR y, x, y
```

All intervening cells are blank. Let `W(k)` be the initial width needed
for `k` packets including the control. For a remaining width `n`, use
`D(4) = 4` and `D(n) = 2^n` when `n > 4`. Compute the widths backwards.

```
W(0)   = 4
W(k+1) = 2 D(W(k)) + W(k)
```

With `k+1` packets left, wait `D(W(k))` ticks. The last packet takes
four ticks. The two-packet layout takes 4,096 then 4 ticks and occupies
8,204 cells. A third packet prepended by this construction alone would
take `2^8204` ticks before the other two steps. These are sufficient
delays for this proof. The much shorter [two-write experiment](PrimeSwitchMarker.md)
uses different correction bits and makes a weaker assertion about the
remaining cells.

## Why the next operation works

* [Marker.collision](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerPacket.lean)
  handles every positive multiple of four ticks. In four ticks the
  travelling marker advances through blanks and the packet's five bits
  return on their original eastward rays. The final encounter replaces
  the control and restores the four-cell marker.
* [Marker.retained and Marker.one](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerReturn.lean)
  compare with a reference run in which every cell east of `x` is blank.
  The reference prefix of `n+1` rays starting at `x` returns in `2^n` ticks
  by [Returns.extend](../../../Rule30/BobbinLogicTailPrimeEpochCycleWait.lean).
  The real marker can affect only the first four cells of the arriving
  window. All later cells agree with the reference run, including an
  arbitrary raw suffix of `n−4` bits.
* [Ready.consume and Ready.unread](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerRead.lean)
  induct over every split of the instruction list. At an instruction
  boundary the unread strip has its original contents.
* [Marker.execution and Marker.write](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerTape.lean)
  give the result on a single ordinary Rule 30 evolution. At tick `t`
  after arrival the control is at physical site `p−t`, on the eastward
  ray initially holding this packet's `y`. Each input pair is present
  literally at installation and again at the start of its operation.

## Replay and scope

Run `make orbit_fast` and
`python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_marker_tape`.
The [test](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_marker_tape.py)
checks single packets, two raw suffixes, and every assignment of five
input cells in the two-packet layout. In the last check the native runner
compares the entire remaining 12-cell window after 4,096 ticks.

This is a finite, one-way sequence with a one-bit state. Each packet
is consumed once. No theorem here makes an unbounded sequence from a
fixed finite patch, revisits earlier packets, or implements a halt test.
