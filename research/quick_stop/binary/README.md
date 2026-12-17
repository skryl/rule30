# Either writer can break the clock after two misses

Run the cyclic tag program **ε, 10** from phase zero. Mark a one
at phase zero. On every tape **0b0c** that phase first discards two
zeros. The commands in between can each write 10. At the third
visit to phase zero the Queue either reads a **generated one** or
has run out of tape.

Watch **site 3** from tick zero. It keeps repeating `10101111100`
until an unexpected high completes `11101`. This happens exactly
when **b or c is one**. With a fifth digit on the input,
**0b0cd**, the result instead equals **d**.

All five data addresses are fixed. Changing one variable digit
within either family changes just one initial cell. The
[oscillator](../free/README.md) receives no commands, timing
information or verdicts during its evolution.

## Two different paths to the same generated tape

| Tape | Phase 0 miss | Phase 1 | Phase 0 miss | Phase 1 | Phase 0 mark |
| --- | --- | --- | --- | --- | --- |
| 0001 | 0001 at 0 | 001 at 3 | 01 at 9 | **1 at 21** | **10 at 157** |
| 0100 | 0100 at 0 | **100 at 3** | 0010 at 133 | 010 at 145 | **10 at 169** |

Each entry lists the current tape and ordinary tick. The bold
phase-1 command consumes a one and appends 10. On 0001 the marked
head at site 244 is physically **high**. On 0100 the marked head at
site 256 is physically **low**. The moving reader decodes them as
the same logical bit. The stationary receiver accepts operand 39
on both paths. The later mark produces the earlier first break.

| Tape | First marked tick | Site | First successful receiver sample | First break |
| --- | ---: | ---: | ---: | ---: |
| Empty, 0000, 00000 | Exhaustion | — | Never | Never |
| 00010, 01000, 01010 | Writes forever | — | Never | Never |
| 0001 | 157 | 244 | 1287 | 1319 |
| 0100 | 169 | 256 | 1078 | 1110 |
| 0101 | 665 | 752 | 1023 | 1055 |
| 00001 | 45 | 132 | 572 | 604 |
| 00011 | 285 | 372 | 385 | 417 |
| 01001 | 297 | 384 | 550 | 582 |
| 01011 | 1305 | 1392 | 1430 | 1462 |

Every positive has a sole `11101` at site 3 and a simultaneous sole
`11011` at sites 0 through 4. From then on, every 45 samples at site
3 include an eleven-tick disagreement. Each negative stays in phase
forever.

## What changes the result

On a separate copy, invert exactly one of the following cells.
Each intervention preserves the original rhythm forever, suppresses
every spatial report, and eliminates **every** proposed Queue parse
at the successful command tick under the original calibration.

| Tape | Writer | Generated head | Original head |
| --- | --- | --- | --- |
| 0001 | Site 110 at 21 | Site 244 at 157 | — |
| 0100 | Site 95 at 3 | Site 256 at 169 | — |
| 00001 | — | — | Site 132 at 45 |

The parse proof finds a rightmost discrepancy strictly between two
successive clock taps. Every genuine age change has its rightmost
discrepancy on a tap. The finite reader reaches far enough to
expose the mismatch on all five altered histories.

On 0101, 00011, 01001 and 01011, changing just the marked cell at
the listed tick is too late to affect the first break. Lean proves
agreement through site 4 up to and including that break. These four
cases establish agreement of outcomes without showing a signal
from the late head. On every five-bit input, changing initial
site 87 alone switches between permanent silence and a break.

## A shorter moving reader

The [binary reader](../../../Rule30/CompassQueueBinaryClock.lean) uses
bijective base two. For tape w in head-first order let

~~~text
B(w) = Σᵢ (1+wᵢ) 2^i
age(k,w) = 2^k (2 B(w) + 5)
~~~

The number of trailing zeros gives the completed command count k.
Removing the head adds 3 times 2^k on a zero or 2^k on a one.
Writing a word v after the surviving tape u then adds
2^(k+2+length(u)) times B(v). All durations are positive.

The [radix-four reader](../four/README.md) had a separate end
digit. Here the initial age E and total appendant length m give a
computable length bound at command k,

~~~text
floor(log₂ E) + k max(0, m−1).
~~~

Checking enough digits for both the proposed word and this bound
prevents a longer tape from imitating its low end. The bound grows
with the command count. The proof applies to every finite tape and
every raw cyclic table. One unit of age costs one physical tick
on this installation. The external moving reader validates the
computation. The stationary alarm only needs its local samples.

## Installation and scope

Use the usual western half-line, the following 96 bits starting
at site 1, lowest site first, then zeros to the right.

~~~python
0x995825fa1a5a8e | (bits(tape) << 59)
~~~

[The encoder](quick_stop_binary.py) uses one fixed mask per length
and literal bits at sites **93, 92, 90, 89, 87**. Sites 61 and 62
identify the length. The header reads 10 starting at site 96.
A finite search selected the masks and the shared lower strip.

On the three productive negatives, the raw Queue keeps writing
and missing at strictly increasing command dates. Their receiver
enters a permanent waiting set by tick 264. The positive cases
reach only the third visit. Detection of arbitrarily late generated
marks on unbounded input lengths remains open.

Import [QuickStopBinaryResult](../../../Rule30/QuickStopBinaryResult.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Pairs`. Use
`first_path`, `second_path`, `third`, `fifth`, `either`, `edges`,
`first_reject`, `second_reject`, `direct_reject`, `late`, `productive`,
`unbounded`, `correspondence`, `single` and `correct`.

~~~sh
make orbit_fast
python3 -m research quick_stop_binary --edits
python3 -m unittest discover -s tests -p test_quick_stop_binary.py
lake build Rule30.QuickStopBinaryResult
~~~

The replay checks 13 ordinary runs and nine edits. The infinite
claims use the proofs.
