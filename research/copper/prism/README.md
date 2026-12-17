# Regenerated 0110 contacts for arbitrary marked cyclic tag programs

[Lean entry point](../../../Rule30/CopperPrismCalendar.lean) · [Replay](copper_prism.py) · [Tests](../../../tests/python/copper/test_copper_prism.py)

For any marked cyclic tag program `p`, input `w` and block number `j`, one
finite Rule 30 installation tests whether a genuine regenerated flag is at
the head of that block. It has fixed periodic backgrounds and an always
listening station at the origin. An ordinary live block and even an empty
continuation keep the station silent forever. The input contains only the
original data. It has no initial flag, designated trigger bit or answer
switch.

**The installation uses a computed appointment.** It computes the elapsed
age through the selected block. This already encodes the answer to that
particular test. The result is a family of finite installations. It does
not give one local detector for a computation of unknown length.

## Source and physical pin

As in [Siren](../../compass/siren/README.md), the marked event is reading a one at the
designated instruction of the original cyclic tag target. Replace each
source symbol by eight ordinary binary commands.

| Symbol | Code | Last four bits | Appended data |
| --- | --- | --- | --- |
| 0 | `00101010` | `1010` | Empty |
| 1 | `11101010` | `1010` | Encoded original appendant, or a flag at the marked instruction |
| Flag | `00010110` | `0110` | Two fresh flags |

Offset 1 performs the ordinary write. Offsets 3 and 5 each regenerate one
complete flag. The sampled command is `k = 8j+4`, between these two writes.
Its first raw bit is zero exactly on a flag. The ending `0110` occupies
four successive physical queue reads at different ranks and times. It is
not a four-cell horizontal pattern.

`Prism.link`, `tracks` and `reserved` relate the entire recoded execution to
Siren, including its behavior after the first marked event. The pre-mark
ordinary data follow the original target. `Prism.written` and `children`
describe both writes and when each child reaches the head. After a marked
read, flag trains of arbitrary length occur arbitrarily late. Empty tape
after an unmarked run is covered by a high default bit. This default is
proved as a statement about the installed physical cell.

For the socket `q = Prism.socket p w j` the initial row is
`Prism.x p w j = (Prism.encoding p j).row w`. The initial patch has the
Canal wall on its left and zeros on its right.

* `Prism.execute` gives the moving parse and positive, unique duration of
  each live queue transition. `exposed` proves the literal bit on each tap
  through command `k`.
* At `q.tick` the raw cell at `q.origin` is the physical input pin. A low
  pin sends the first stationary `01` to sites 0 and 1 at
  `q.due = q.tick + 72 + 129 q.links`. Equivalently, the period-13
  heartbeat at column 0 eventually fails. High pins suppress both events
  for all time. See `pin`, `first`, `never`, `pulse` and `exactSignal`.
* `veto` and `erased` concern a diagnostic copy. Flipping just the low pin
  removes every report forever and defeats every old-head parse at the
  edited tick. `ignite` treats the reverse edit. The ordinary proof uses
  neither edit.
* `retry` covers both genuine children of a missed flag. Choosing the
  second child also leaves the first child unreported. `retryBank` gives
  any requested number of preceding silent complete `0110` reads on the
  same ordinary orbit. Those are real missed raw markers. There is no
  claim that a launched Canal pulse was lost in transit.

For example, take appendants `001`, `010`, empty and mark instruction 2.
The input `010110` first meets the marked condition at source step 11.
Block 18 presents the first flag and its children arrive at 25 and 26.
In the installation for block 26 the four literal reads at 18 and 25
complete before the selected pin. The input `010010` instead returns to
itself after three ordinary steps, with no marked one.

## What is common across installations

`Prism.movie` proves more than agreement of the sampled bits. After
translating both rows to align the header, every larger installation has
the same entire eastern moving half-line, from the earlier tap inclusive,
at **all** times. Each successive calibration only extends the region to
the west. No previously exposed bit is overwritten. `Prism.preserved`
gives the old pin value within the newer installation.

`Prism.limitRow` is a computable common limit without a block parameter.
It uses only the program clock and input age to set its cells. By
`allTime` and `uniform` this one orbit has all the raw contacts. No
periodic western tail or fixed local receiver is established for it.
Recognizing the contacts on this row still uses externally selected times
and positions.

## Quantifiers and limitation

`Prism.family` proves

```
original target reaches a marked one
    iff some installation j reports at the origin.
```

`Prism.trains` strengthens the positive direction to arbitrarily long,
arbitrarily late consecutive ranges of successful installation numbers.
`Prism.noFalse` gives all installations and all times on negatives.
`Prism.blocked` also excludes canonical pulses on every upstream link on
negatives.

For clarity, let `E` be the encoded input age, and let `D` be the elapsed
age supplied to the installer. The actual physical date is the header
period times `D`. The theorem `Prism.calendar` proves

```
installation j reports  iff  floor((E + D) / 2^k) mod 4 = 3.
```

This supplies a direct test of information already present in the chosen
date. With the same input age and elapsed age at the same command, even
different programs must give identical outcomes. One finite initialization
that delivers some authentic flag without computing a successful date
remains open.

## Independent checks

```sh
lake build Rule30.CopperPrismCalendar
python3 -m unittest discover -s tests -p test_copper_prism.py
c++ -O3 -std=c++17 native/copper_guard_bank.cpp -o /tmp/prism-bank
python3 -m research copper_prism --native /tmp/prism-bank
```

The Python sweep checks 1,575 marked program and input cases, with one or
two instructions, appendants up to length two, every marked slot and
inputs up to length three, over twelve blocks. Separate shortened Rule 30
strips check the calibration and extension laws, then replay receiver cones
with and without edits. The enormous full production schedules and
infinite silence guarantees are addressed by the Lean proofs.
