# Feeding one arithmetic result into another

The first sum is an increment of a binary word. Each newly formed digit
enters an eight-cell packet and becomes a live operand of the second
addition. At a fixed word width, changing the two operands leaves the
clock, coordinates, detector and exterior periods unchanged.

## Arithmetic

`Rule30/DoubleTapePentSerialAdd.lean` defines three register states.
State 0 means both carries are clear. States 1 and 2 mean C or H alone
is set. Each column processes independent bits x and y in little-endian
order, with these equations over the integers.

```
w + 2 C' = x + C
z + 2 H' = w + y + H
```

C' can be high only when x = C = 1. In that case w = H = 0 and H' is
low. This invariant leaves exactly three joint carry states at column
boundaries. The intermediate packet requires five states.

| Packet label | First sum w | Outgoing C' | Incoming H |
|---|---|---|---|
| 0 | 0 | 1 | 0 |
| 1 | 1 | 0 | 1 |
| 2 | 0 | 0 | 0 |
| 3 | 1 | 0 | 0 |
| 4 | 0 | 0 | 1 |

If `a,b,c` are the raw sites +2, +5 and +7 of the packet, then
`w = (b AND NOT a) XOR c`, `C' = a AND NOT c`, and `H = c`.
`SerialAdd.registers` proves all three observations on the same row.

## Physical trajectory

The two gaps are g = 4 + 4a and h = 4 + 4b for arbitrary naturals a,b.
The first contact uses a [Front](../front/README.md) cell with
pending digit NOT x. The second sends the resulting packet across the
second gap to pending digit NOT y. Its newly written command is
`60081 + 262144 z`, followed by `457941, 280621, 377568, 233232, 140453`.
The reader and active carry determine the next packet, leaving the
whole lower continuation available.

These coordinates are relative to the initial packet of each column.

| Event | Tick | Site |
|---|---:|---:|
| Pending NOT x | 13 | −8−2g |
| First sum w | 14+g | −7−g |
| Intermediate packet start | 66+g | −30−g |
| Pending NOT y | 79+g | −38−g−2h |
| Second sum z | 80+g+h | −37−g−h |
| Next packet start | 158+g+h | −72−g−h |

The first packet starts at tick 533, 246 sites west of the station's
flag site. For n columns the stationary return time is

```
T = 5836 + n (878 + 11 (g + h)).
```

`Layout.Live.equations` proves the two word identities directly for
samples of one orbit. `Layout.Installed.send` returns phases 3, 2, 0
for carry states 0, 1, 2. `Layout.Installed.branch` connects this
phase through any fixed five-entry table to the initial register of a
subsequent word after another 6566 ticks.

`Layout.influence` proves that toggling the first sum digit as it is
written toggles the second sum digit exactly 66+h ticks later.
`Layout.Installed.returned` proves that toggling either newly written
command has the same effect on the final phase as complementing the
corresponding input digit. This holds at any column with no other edits
and with the complete following instruction still available.

## Comparison and fixed alarm

Supply X and the n-bit complement of Y with incoming register 1, where
X+1 and Y fit in n bits. The first sum is X+1 and the second is
(X−Y) mod 2ⁿ. The second carry is high exactly for X ≥ Y.
`SerialAdd.independent` proves the two projections of this operand
list depend only on their respective inputs and n. Inverting the lower
tape into an initial Rule 30 row can mix input bits across sites.

`Layout.compare` proves the fixed 64-site detector first fires exactly
at T + 78 + 820 (20 + floor(T/4)) iff X ≥ Y. `Layout.order` excludes
all hits for X < Y. `Layout.output` supplies a finite patch between
fixed period-101 west and blank east exteriors with a logarithmic
choice of n. `Layout.edited_first`, `edited_detect` and
`before_quiet` cover either one-site edit on this translated board.

```sh
lake build Rule30.DoubleTapePentSerialAddAlarm
python3 -m unittest discover -s tests -p 'test_double_tape_pent_serial_add.py' -v
python3 -m research double_tape_pent_serial_add 0 1 --width 2 --scan
python3 -m research double_tape_pent_serial_add 0 1 --width 2 --edit 0 --scan
```

In this example there is no ordinary hit. Flipping the first sum at
tick 551 changes the next sum at tick 621 and produces a first hit at
tick 1,616,686. Both full scans are reproducible above. The Python
reader samples before an intervention, so its `first` field includes
the original edited digit while `saved` gives what was actually carried.

## Scope

These are single sweeps over explicitly supplied finite words. The
first sum is consumed in flight, one digit at a time. Only the final
carry state returns to the station. Reusing an entire output word in an
unbounded sequence of later instructions remains open.
