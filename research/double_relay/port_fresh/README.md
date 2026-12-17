# Two generated digits wait behind every older symbol

Start a cyclic tag program with two independent controls a and b.
Each control appends a single digit, including a genuine 0 when
the control is low. Both digits must wait for an arbitrary older
word D and a sentinel 1. They then supply the two inputs of the
[admission program](../port_admission/README.md) on the same
Rule 30 orbit. A fixed detector reports the resulting variable
length payload.

The source program specifies the next older word M, of length
r = |D|. The first physical command cycle depends on D. Subsequent
cycles depend on M. Neither depends on a or b. All four initial
rows agree outside sites −2 through 31. Each physical cycle
uses the same stationary read and write locations.

## A source round

Write R(c) for the two digits c followed by its complement. The
initial tape is R(a)R(b)D1. Each consecutive pair of rules 1, 0
appends exactly one singleton from the corresponding pair of
controls. For c = 0 the first rule skips and the second writes 0.
For c = 1 the first writes 1 and the second skips.

| Completed source steps | Remaining tape | Next appendants |
|---:|---|---|
| 0 | R(a)R(b)D1 | 1, 0 |
| 2 | R(b)D1a | 1, 0 |
| 4 | D1ab | r empty rules |
| 4 + j for 0 ≤ j ≤ r | D with j symbols removed, then 1ab | empty while j < r |
| r + 4 | 1ab | 1 |
| r + 5 | ab1 | 0, 0010, 1 |
| r + 8 | payload below | six final rules |
| r + 14 | R(b)R(!a)M1 | begin next round |

The new a and b are read in order. The first may append 0 and
the second may append 0010. The last 1 appends 1. This makes the
payload order observable. Reversing the two enabled writes would
give 001001 instead of 000101.

| ab | Payload | Zero-based high positions |
|---|---|---|
| 00 | 1 | 0 |
| 10 | 01 | 1 |
| 01 | 00101 | 2, 4 |
| 11 | 000101 | 3, 5 |

At final positions 2 and 3 use empty rules. At i in {0, 1, 4, 5},
take the unique pair whose last high is at i. Its fixed rule writes
5 − i zeros followed by R(b)R(!a)M1. The rest of the round consumes
that padding. The pair transforms by (a,b) ↦ (b,!a), so each of
the four possible inputs is visited repeatedly. The source never
empties. The detector reports data highs.

## Physical writes and return

Let P = 4r + 16 and number packets n = Pk + i in round k, starting
from zero. Each packet is measured at tick **6566n + 663**. Read the
pair at sites **−301 and −304**, in that order. The four nonzero
station labels carry 01, 11, 10 and 00 respectively. A packet
arrives at the fixed station **−2, 7, 18, 27** after 5903 more ticks.
All sites below −2 then agree across all four choices.

| Packet offset i | Raw pin pairs in order |
|---|---|
| 0 through 2 | (a,b), (!a,b), (a,b) |
| 3 through 5 | (b,a), (!b,a), (b,a) |
| 4j + 6 through 4j + 9 for older bit d | (a,b), (a XOR d,b), (a,b), (b,a) |
| 4r + 6 | (a,b) |
| 4r + 7 through 4r + 9 | (a,b), (b,a), (a,b) |

The completed writes are visible at offsets 2 and 5. Their first
pins recur at 4r + 7 and 4r + 8. XOR of the first two readings at
each older crossing recovers d even after an intervention on a or b.
The source heads can be recovered using scheduled reads of the pins
and station.

During the six final phases an all-tick detector compares the same
4450-cell word starting at **−4904**. It fires exactly at

```text
6566(Pk + 4r + 10 + i) + 1118
```

for the high positions i in the payload table, with no hits elsewhere.
This channel needs no timed read, and its observations never feed the
command generator.

## Editing a generated digit

Take initial pair 11 and any round 4k. Choose either A (first digit)
or B (second digit), and any number p of older symbols already read.
At p = 0 flip site **−301** on packet 2 for A or 5 for B. For
1 ≤ p ≤ r flip that same site on packet 4p + 4 for A or 4p + 5 for B.
All offsets are relative to the chosen round. Only one cell changes.
The companion at −304 is retained. The edited pin reaches site 7
after 5903 ticks and the entire western command tape stays common at
every future return. Every older read remains correct, and the newly
selected pair controls all later rounds.

For D = 1 and M = 0 these are independent runs from one physical
initial row. Each of the two edit times in a row below works alone.

| Edit | Tick before any older read | Tick after the older read | Pair reused | Detector hits in round zero |
|---|---:|---:|---|---|
| None | — | — | 11 | 112740, 125872 |
| A | 13795 | 53191 | 01 | 106174, 119306 |
| B | 33493 | 59757 | 10 | 99608 |

The older digits are supplied by the program and input. Only two
independent generated digits are held through an arbitrary older
distance. This construction does not establish unbounded live storage
or a universal cyclic tag simulation. For a fixed supply the input
patch plus western period has bound 46 + T + 2^(2T) where
T = 6566(1 + 2P).

## Proofs and replay

Import `Rule30.DoubleRelayFreshHeads`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh`.

* `singleton`, `ordinary`, `reached`, `live` and `faithful` prove the
  insertions, cycles and physical readout for every source step.
* `encoded`, `bound`, `initialCommon`, `common`, `writes`, `crossed`,
  `behind`, `returned` and `emitted` describe the shared installation,
  retained pair and actual FIFO return.
* `detect`, `signalAt`, `independent`, `unchanged`, `readAfter`,
  `preserved`, `consumed`, `detectAfter` and `changedSignal` cover the
  continuous detector and the single-cell interventions.

```sh
lake build Rule30.DoubleRelayFreshHeads
python3 -m research double_relay_port_fresh 1 --later 0
python3 -m research double_relay_port_fresh 1 --later 0 --flip A
python3 -m research double_relay_port_fresh 1 --later 0 --flip B --after 1
python3 -m unittest discover -s tests -p test_double_relay_port_fresh.py -v
```

The replay prepares the command tape before running Rule 30 and then
checks the measured packets and full detector stream against the source.
The physical tests use the repository's orbit_fast and preload_fast.
