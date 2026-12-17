# A single-cell transmitter and an unbounded delay line

All results below concern ordinary Rule 30, in the namespace
`Rule30.Quick.Seven`. A stationary observer reports whenever sites
0 and 1 read `01`, in that order. The periodic background at tick zero
is the 15-bit tile `0x2887`, repeated in both directions with bit 0 at
site 0 and bits in increasing order of position. Its time period is
seven. It never triggers the observer.

## A single raw bit

Set site `1788+15n` to one, keeping the background through
`3674+15n` except at that one site. No conditions apply to more distant
sites on the right. The first report is exactly at tick
`9624+70n` for every natural number n. The theorem `solitary` allows
this arbitrary suffix. With the background retained everywhere else,
`detects` proves that the observer eventually reports exactly when
the raw bit is one.

Consequently one can store a list of flags at sites `1788+1890k`.
The first one in slot k causes the first report at `9624+8820k`.
Any number of later flags may be high. An all-zero list stays quiet
forever. `Scan.reads` proves the exact first-hit statement even for an
infinite stream. `Scan.encoded` and `Scan.reports` instantiate the
finite-patch encoding with fixed period-fifteen tails.

## Two bits and a stopwatch

The following three layouts use the same background and observer.
Each starts with a fixed patch and accepts two raw bits a and b.
For block n, add `15n` to the listed sites and `70n` to every tick.

| Layout | a | b | first hit 00 | 10 | 01 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| pair | 227 | 228 | 1042 | 1063 | 1182 | 1035 |
| parity | 345 | 346 | 1595 | 1546 | 1546 | 1658 |
| inverse | 225 | 230 | 965 | 965 | 965 | 1042 |

The base patches for input 00 XOR masks `0xfbd37`, `0xdf779` and
`0xefe03` into the background at offsets 225, 330 and 210 respectively,
again shifted by `15n`. Then set the two raw sites directly.
`Channel.raw` and `Channel.clear` certify the layout.
`Channel.receives` proves first arrival for any right suffix starting at
the offset plus 330, 435 or 315 sites respectively.
`Channel.recover` proves that the first arrival in the pair layout
uniquely identifies both bits.

An optional input-independent patch on the left turns a deadline into
an eventual-report test. The patch uses an alternating far left tail
and the same period-fifteen right tail as above. `First.deadline`
proves that arrivals by the deadline are unchanged. The observer never
reports for later arrivals. `Channel.tests` gives five resulting gates
using the same observer and adding `70n` to these deadlines.

| Layout | Deadline | Reports exactly when |
| --- | ---: | --- |
| pair | 1035 | a AND b |
| pair | 1042 | a XNOR b |
| pair | 1063 | b implies a |
| parity | 1546 | a XOR b |
| inverse | 965 | a NAND b |

## Proof and reproduction

`QuickWaveTable` verifies a 70-step cycle of finite conditions on
the leading edge of a disturbance. At each cut, finitely many leading
words are allowed, with an unrestricted suffix. The verified
transition checks all relevant fresh suffix bits. The next cycle
starts 15 sites further left. `QuickLaunch` proves that the finite
transient calculations for each layout enter this cycle. In particular,
`QuickWaveBit` certifies a transient of 1,764 ticks for the single cell.
Induction on distance gives the unbounded times and excludes earlier
reports. Nothing needs to be changed during the run.

Run `python3 -m research seven_wave` to regenerate the Lean table. Run
`python3 -m research quick_wave --block 53 --suffix 0xffffcffffabffeaffff` for
an independent replay of all layouts by simulating entire light cones.
The replay checks the arrival mechanism before the optional deadline
patch. The Lean proofs include the patch.

The results establish a first report for one message or the earliest
flag in a list. The observer may report again. This leaves repeated
message delivery, dynamically generated messages and universal
computation open.
