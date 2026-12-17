# Two zero tests on the same binary register

A single bank of X digits goes through two debits and two restorations.
Its outgoing zero signal selects an operation on an independent Y.
Changing one bit after the first debit, or after the first restoration
when a borrow reached that bit, changes the second debit, the restored
X value and the branch in exactly the way predicted by toggling that
digit in X. The entire waiting Y tape stays intact.

[The source theorem](../../../Rule30/DoubleRelayRestoreSource.lean) uses ordinary
two-counter instructions. Run DECJZ X twice, each time undoing a successful
decrement by INC X. The first test rejoins at the second. The second
chooses between two independently specified arms. Each arm can increment
Y, execute DECJZ Y, or return immediately. The raw register measurements
and two physical decision bits give both natural balances and the exit
label.

## Four writes on one ray

At the start of each digit the ten cells beginning at S hold either
216 for borrow or 0 for hold. Bits are packed with the low bit at
the western end. The eighteen cells immediately west of S contain
`72079+131072d` with data bit d at S−1. Let q be the incoming
borrow. [The digit proof](../../../Rule30/DoubleRelayRestore.lean) gives the
following samples on a single right-moving ray.

| Local tick | Site | Value |
|---:|---|---|
| 0 | S−1 | d |
| 2 | S+1 | d XOR q |
| 3 | S+2 | d |
| 4 | S+3 | d XOR q |
| 5 | S+4 | d |

At tick 11 the next packet starts at S−7 with borrow q AND NOT d.
The proof checks all sixteen eastern continuations that can enter
the cone of this packet. After either permitted intervention, all
cells west of that packet agree with the ordinary row.

[The bank proof](../../../Rule30/DoubleRelayRestoreBank.lean) sums these
measurements over k digits, low bit first, on a staggered schedule.
On an ordinary run starting with borrow, both debits give
`(X−1) mod 2^k` and both restorations give X. The raw zero bit
at tick 11k and site S−7k+3 indicates X = 0. The all-ones raw
underflow word is temporary. The natural value on the zero exit
of DECJZ X remains zero.

## A live intermediate value

[Armed.modified](../../../Rule30/DoubleRelayRestoreEdit.lean) concerns a
single intervention at digit i, for any 0 ≤ i < k. Both choices
use tick `11i+p` and site `S−7i+p−1`.

| Phase p | Cell to toggle | Required condition |
|---:|---|---|
| 2 | First debit | Any X |
| 3 | First restoration | 2ⁱ divides X |

The condition for phase 3 means the borrow reached this digit.
The second debit, final restoration, zero result and protected
continuation are all those of X XOR 2ⁱ. This can switch the branch
in either direction, including for arbitrarily high bits. Edits
are counterfactual checks. The ordinary orbit uses none.

[The bridge](../../../Rule30/DoubleRelayRestoreBranch.lean) maps the ten-cell
result to the [signed router](../signed/README.md) in five ticks.
Flipping just the raw zero cell also switches its output. At tick
11k+12 and site S−7k−8 the selected operation reaches Y. The same
Y digits accept all nine possible branch programs.

## Fixed detector

[The alarm theorems](../../../Rule30/DoubleRelayRestoreAlarm.lean) cover
every tick. The 137-cell stationary detector fires exactly at the
specified date if the selected operation is DECJZ Y and Y is zero.
After either stored digit intervention the same result holds using
X XOR 2ⁱ, with the same date. The detector reports Y underflow.
Source labels are decoded separately.

For the Lean installation let `h=ceil((11k+5l+14)/13)` and
`n=2049(h+113)`, with l the width of Y. The first X packet
starts at S = 6n+7h−4k−5. The detector date is 13n+4. The Python
replay checks a shorter quiet strip explicitly. Both installations
use a periodic western exterior and blank eastern exterior.

For X = Y = 0 and k = l = 6, the compact replay starts at S = 1630.
The first restored bit of digit 4 is at tick 47 and site 1604.
The zero test arrives at tick 66 and site 1591.

| Trajectory | Second raw debit | Final X | Zero signal | Y operation | Natural Y | Detector hits |
|---|---:|---:|---:|---|---:|---|
| Ordinary | 63 | 0 | 1 | Increment | 1 | none |
| Toggle the restored bit | 15 | 16 | 0 | Decrement | 0 | 3462 |

The four observed words are sampled digit by digit. Only one
outgoing borrow packet is needed for the two tests. This gives
a finite fragment with reuse on the intervening writes. Returning
the final restored X and updated Y to reusable bank layouts for
an arbitrary sequence of further instructions remains open.

## Replay

```sh
lake build Rule30.DoubleRelayRestoreAlarm
python3 -m unittest discover -s tests -p test_double_relay_restore.py -v
python3 -m research double_relay_restore 0 0 --k 6 --l 6
python3 -m research double_relay_restore 0 0 --k 6 --l 6 --edit 4 3
python3 -m research double_relay_restore 16 31 --k 6 --l 6 --edit 4 2
```

The replay samples before a requested flip at the same tick.
The tests include independent physical sampling, all nine arms,
both intervention phases, all eligible edits of five-bit words
and an 82-bit case. Lean names are under
`Rule30.Two.SignedRelay.Restore`.
