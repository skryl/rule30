# A physical five-phase sweep

[Print.complete](../../../Rule30/PentaPrintGeneration.lean) runs all five
rules of [Penta](../overview/README.md) on **any finite tape in one Rule 30 orbit**.
It starts from one finite patch between a fixed period-533 western
background and zeros to the east. The patch depends on the payload P,
starting write phase s and old tape A. The installer concatenates one
fixed command word per old digit. It never evaluates the sequence of
write phases or supplies the new digits.

**One generation is proved.** The output consists of spaced five-bit
words, with blank slots where nothing was written. A reader samples
fixed addresses, drops blanks and reads the final phase from three
physical cells. The output still needs a route to the next sweep.
Reinstalling a new patch for every generation would require outside
work. Rule 30 universality remains open.

## Example

```sh
make preload_fast orbit_fast
python -m research penta_print 21 3 01234
```

The first argument is the fifth rule's payload. Start the write
pointer at 3 and consume the tape 01234. Each group below contains
the five measured bits from a single output slot.

| Old digit | Phase before | Short slot | Payload slot A | Payload slot B | Phase after |
|---|---:|---|---|---|---:|
| 0 | 3 | 00010 | 00000 | 00000 | 3 |
| 1 | 3 | 00010 | 00000 | 00000 | 0 |
| 2 | 0 | 10000 | 00000 | 00000 | 0 |
| 3 | 0 | 00000 | 00000 | 00000 | 1 |
| 4 | 1 | 00000 | 00010 | 00100 | 1 |

The result is 33032 with phase 1. The two payload slots carry
different digits because the same live phase adds to 2 and to 1.

## How the physical bit is made

At a command launch, label the packet's eight cells 0 through 7.
Command b is at −1. With phase p in the packet, eight ticks later
that same site is high exactly when b is low and p equals 4.
[Print.flash](../../../Rule30/PentaPrintTap.lean) proves this for every
continuation. A complete launch takes 39 ticks and shifts the frame
18 sites west. A low rotates by three. A high exchanges phases 2 and 4.

Both 00011 and 11000 subtract one from the phase. The former exposes
the comparison on its first launch. The latter suppresses it.
Five repetitions give a one-hot word or five zeros and return the
phase to its original value. Two eight-launch rotations place the
wanted offset before the comparisons and undo it afterwards.
[Print.raw](../../../Rule30/PentaPrintLetters.lean) checks every slot.

The initial 15 launches per old digit place its own one-hot label
on the command wire and preserve the phase. The label and the
following instructions are both encoded by the installer. The
machine does not derive those instructions by rereading the label.
Rules 0, 1 and 2 enable the first slot. Rule 3 enables no slot.
Rule 4 enables each payload slot with its own offset. The last
eight launches advance the physical write phase by two for rule 1,
one for rule 3 and zero otherwise. [Print.register](../../../Rule30/PentaPrintSurface.lean)
proves the correct packet at every prefix.

## Where to measure

With m payload digits and n input digits, let C = 64 + 41m and
N = 8 + nC. The patch occupies sites 1 through 8430 + 1617N.
Launch j starts at tick 196 + 39j and site Z − 18j, where
Z = 41(209 + 39N) + 35 + 18N.

For old digit i, put J = 8 + iC. All indices start at zero.

* Read the phase packet at J. Read the final packet at N.
* Read label bit k on wire −1 of launch J + 3k.
* Read bit k of slot q on wire −1 of launch J + 23 + 41q + 5k,
  **eight ticks after** that launch, at its original wire site.

The addresses depend only on the two lengths. The
[replay](penta_print.py) builds the physical patch, requests all
the samples in one pass and decodes them without the transition
table. The [tests](../../../tests/python/penta/test_penta_print.py) independently run
the binary appendants and compare all five incoming phases, all
five rules, duplicate payload digits, empty payloads and empty tapes.

```sh
lake build Rule30.PentaPrintLetters
python -m unittest discover -s tests -p test_penta_print.py -v
```
