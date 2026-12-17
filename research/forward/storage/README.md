# The last write chooses the next address

A sweep adds one pair of storage cells. The controller toggles exactly
one of them. On the next sweep **the value just written chooses which
cell of the next pair to toggle**. The other value can be arbitrary.
Both values return at the same rays, two ticks after the choice,
and again on every later sweep.

There is one ordinary Rule 30 run for each finite input. Every new
sweep displays all earlier updated pairs in reverse order, two
ordinary ticks apart. At any position in this display the pair
controls the following pair at the same elapsed tick on the next
sweep. A single input suffices for infinitely many sweeps.

[Physical theorem](../../../Rule30/ForwardStorage.lean) ·
[Two-sweep law](../../../Rule30/ForwardStorageSweep.lean) ·
[Change one physical cell](../../../Rule30/ForwardStorageEndless.lean) ·
[Replay](forward_storage.py)

## Follow the writes

```sh
python3 -m research forward_storage --header 11 --sweep 3 --all 10 01 10 00
```

Cells in a pair are numbered 0 and 1, with cell 0 printed first.
NAND of the two header bits chooses the first destination. In the
example, `NAND(1,1) = 0`.

| Sweep | New record | Incoming address | Old cells | Updated cells | Value sent |
| ---: | ---: | ---: | --- | --- | ---: |
| 0 | 0 | 0 | 10 | 00 | 0 |
| 1 | 1 | 0 | 01 | 11 | 1 |
| 2 | 2 | 1 | 10 | 11 | 1 |
| 3 | 3 | 1 | 00 | 01 | 1 |

At the beginning of sweep 1, record 1 has become `11`. At the
beginning of sweep 2, record 2 has changed from `10` to `11`.
Changing just **cell 0** of the updated record 1 in a diagnostic
copy would change the choice for record 2 to 0 and its new value to
`00`. Changing just cell 1 of record 1 would leave record 2 at
`11`. Both tests allow the two bits of record 1 to vary independently.

Sweep 3 displays records 3, 2, 1 and 0 at elapsed ticks 0, 2, 4
and 6. The raw cells show the original pair one tick after each
updated reading. They are recoverable on all subsequent sweeps.
The physical bits can change between these observations.

## Physical timings

Ray `j` is physical site `t−j` at tick `t`. Record `i` starts at ray
`B(i) = 9 + 50i`. Its two data cells are offsets 7 and 29.
The following times depend only on the indices.

```text
W(n)     = B(n + 3)
start(n) = 2^W(n) − 2(n + 1)
t(n,i)   = start(n) + 2(n − i)     for 0 ≤ i ≤ n
```

At time `t(n,i)` the incoming address is visible at offsets −1 and 0,
the selected cell of record `i` has toggled, the other cell has its
old value, and record `i+1` is available with both original bits.

At `t(n+1,i+1)`, offsets 38 and 49 of record `i` and offset 0 of
record `i+1` hold the selected value. The corresponding cell in
record `i+1` has toggled. Two ordinary ticks later, the entire first
`W(n)` rays of the earlier sample have returned. The
[clock proof](../../../Rule30/ForwardStorageClock.lean) works on every tape,
including after a diagnostic edit.

The [archive theorem](../../../Rule30/ForwardStorageSweep.lean) gives a
decoder for the whole stored word from the row at the start of a
sweep. Run forward for `2(n−i)` ticks and read record `i`. All these
ticks occur consecutively in the physical run. No intervention is
used in the ordinary trajectory.

## Testing causation

The checks below separate the ordinary computation from changes made
only in comparisons.

1. In **any original sweep**, change only the updated cells of any
   record in a diagnostic copy. The selected one determines the
   choice at the same elapsed tick on the next sweep. The other one
   cannot affect that choice. The entire earlier prefix is protected
   at every tick. Two ticks after the next choice, both substituted
   values return. These statements hold for all four substitutions
   and every continuation. See `law`, `exact_choice`, `before` and
   `two_ticks` in [ForwardStorageCausal](../../../Rule30/ForwardStorageCausal.lean).
2. For a test extending **arbitrarily far beyond the compared
   prefix**, choose a sweep `n` and position `i ≤ n` once. A second
   finite preparation agrees with the ordinary input on the first
   `W(n)` rays at every tick. At `t(n,i)` its entire infinite row
   is exact for the comparison. Two ordinary runs then differ at
   exactly one physical site. Equivalently, change only this site in
   the prepared run at the comparison tick. Use the original sweep
   clock shifted forward by `2^W(n)` afterwards. The altered pair
   returns on every future sweep. When every later pair is the
   default `01`, every later write differs **if and only if** that
   single site was the selected cell. The preparation, site and
   clock are independent of the number of later writes. See
   [the preparation](../../../Rule30/ForwardStorageEpoch.lean) and
   `one_physical_site` and `all_future` in
   [ForwardStorage](../../../Rule30/ForwardStorage.lean).

## How it works

In ray order an ordinary tick is
`H(x)[j] = x[j] XOR (x[j−1] OR x[j−2])`, with earlier missing bits
zero. Solving this equation from low to high gives an inverse scan
`T`. The first `W` rays return after `2^W` ordinary ticks, so the
sample at `t(n,i)` agrees there with `T^(2i+2)` of the initial row.

In increasing ray order the nine header bits are `1x01y1011`. Each
raw packet occupies the following 50 rays when it becomes active.

```text
0101100a010011100000100100011b10010000100000010011
```

One scan carries the last two output bits. Denote 00, 10 and
01 by 0, 1 and 2 respectively, with 11 equivalent to 01. The two
scans enter a packet with carries `(0, 2s)` for address `s`.
They leave with carries `(0,0)`, having toggled only cell `s`
among the two data cells. The next two scans can enter this updated
packet with **any** two carries. Even after replacing its two data
cells by `p,q`, they leave with carries `(0,2v)`, where
`v = p` if `s = 0` and `v = q` otherwise.
[Local verification](../../../Rule30/ForwardStorageCore.lean) and
[the handoff](../../../Rule30/ForwardStorageHandoff.lean) give the exact
statements.

The stock is the current packet followed by `H²` of the remaining
stock. Thus the first two scans expose the next raw packet and all
of its continuation. The initial word contains any finite list of
pairs followed by the fixed pair `01` forever. For that default
stock `D`, the recurrence is `D[50+j] = H²(D)[j]`. A repeated
54-bit window repeats forever. The
[period proof](../../../Rule30/ForwardStorageTail.lean) bounds the onset plus
period by `2^54`. The
[encoder](../../../Rule30/ForwardStorageEncoding.lean) gives the same fixed
left background and zero right background for all three preparations.

## Verification and limits

```sh
lake build Rule30.ForwardStorage
python3 -m unittest discover -s tests -p test_forward_storage.py
g++ -O3 -march=native -std=c++17 tests/native/forward_storage_replay.cpp -o /tmp/storage
/tmp/storage --direct
```

The C++ check independently solves the forward equation for the
288 local cases, then checks 64 two-record inputs and their 256
substitutions. It also performs two direct sweeps on the first 89
rays of header `10` and records `10 10` over `2^31` literal ticks.
This example has a shorter prefix period than the uniform bound.

The archive grows and each new write controls a later physical choice.
The recorded writes recur unchanged. Earlier records do not acquire
fresh arbitrary values on successive sweeps. The effective state sent
to the next pair is a single bit and the destination pair order is fixed.
After the finite list ends, the address alternates. General access to
writable unbounded memory and a corresponding halting test remain open.
