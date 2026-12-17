# A generated 0110 survives arbitrarily many later writes

A cyclic tag machine writes its first `0110`, copies **n generated
records** from the front of the queue to the back, and then reads
the mark. At that read a physical Rule 30 cell starts a westbound
packet. One stationary detector word first appears 72 ticks later.
A competing input never generates `0110`, writes forever, and
never produces the detector word.

[FlagResult](../../../Rule30/CopperFlagResult.lean) proves these equivalences
for every n ≥ 0. Both Rule 30 installations at each n are identical
except for one literal input bit. The loader knows the size class
and prepares one opportunity. The result covers these two inputs
per size. A general detector for arbitrary cyclic tag programs
remains open.

## The three events

Number commands and phases from zero. The seven appendants are
`(0000001, 000111, 1, ε, ε, 0, 110)`. Let `Z = 0000001`,
`m = 7n + 4`, `j = 7n + 18` and `K = j + m`.

* The short input is `0010001 0000000 (1000000)^n 0000`.
* The long input adds one high followed by m − 1 zeros.

| Command | Short tape | Long tape |
| --- | --- | --- |
| j | `1110 Z^n` | `1 0^(m−1) 1110 Z^n` |
| j + 3 | `0 Z^n 0110` | `0^(m−3) 1110 Z^n` |
| K | `0110 Z^n` | `1110 Z^n` |
| K + m | `1` | `0001111` |
| K + m + 2 | empty | productive seven-command cycle |

1. **Generation.** The short branch reads the first three highs of
   `1110` in phases 4, 5 and 6. Their appendants are ε, `0` and
   `110`. At j + 3 the marker exists for the first time anywhere
   on the tape. [Scan](../../../Rule30/CopperFlagScan.lean) checks even
   occurrences across input and appendant boundaries.
2. **Read.** At each of n subsequent phase-zero highs the machine
   writes one new Z behind the mark. [Replay](../../../Rule30/CopperFlagReplay.lean)
   proves the physical parse, duration, append and next parse for every
   such copy. The first `0110` head is at K, exactly 7n + 1 commands
   after generation. No phase qualifier is needed.
3. **Exhaustion.** The short tape empties two commands after the
   last Z drains. On the long branch the generated head is `1110`.
   Its extra high writes `000111`, so the subsequent one completes a
   self-reproducing `0001111`. [Quiet](../../../Rule30/CopperFlagQuiet.lean)
   excludes `0110` everywhere on that tape for all time.

## Why the commands meet

The Binary launch age of tape v at command k is
`2^k (2 body(v) + 5)`. Appending `1 0^(m−1)` to the j-symbol input
adds exactly `2^(K+1)` to its initial age. At K the two generated
tapes differ only in their first bit, giving the same age difference.
[Time](../../../Rule30/CopperFlagTime.lean) proves that the elapsed strobe
counts coincide, despite all the extra writes on the short branch.

Let e be that common odd count. The installer uses an odd multiplier
p with `1 + p e` divisible by `2^(K+701)`. One setup interval of
128 ordinary ticks and e strobes of 128p ticks place the contact
at `S = 128 (1 + p e)`. The 18-cell program header repeats every
128 ticks in the moving frame.

## What the receiver sees

The [encoding](../../../Rule30/CopperFlagEncode.lean) has a fixed period-533
western background and a blank eastern background. Both inputs give
the same n. At `31 − S` the encoder copies the first extension bit,
with zero for an absent extension. Every other cell agrees.
The moving clock also records each input's own initial age.

At S, site 31 is the [rank K + 1 tap](../../../Rule30/CopperFlagSync.lean).
It reads zero on the marked head and one on the unmarked head.
[Return](../../../Rule30/CopperFlagReturn.lean) verifies the return of a
700-cell strip at this contact. Zero launches a packet. One locks
the station. Reversing that single cell in a diagnostic copy invalidates
every parse with the original head and exchanges the two responses
through the 72-tick observation interval.

The ordinary detector compares one fixed 527-bit word at sites −510
through 16 every tick. [Past](../../../Rule30/CopperFlagPast.lean) excludes
early reports using a shifted quiet background and three westward
links. The first report at S + 72 on the short branch occurs strictly
before exhaustion. The long branch stays silent forever. No changes
or clock queries are made by the detector.

## Verification

```sh
lake build Rule30.CopperFlagResult
python3 -m unittest discover -s tests -p test_copper_flag.py
c++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/guard-bank
python3 -m research copper_flag --native /tmp/guard-bank
```

For n = 0, K = 22 and e = 196,607,861. The native runner directly
evolves four closed 128-cell moving strips for 1,073,741,824 ticks.
The rightmost changes are at −47 on the reference and 31 on both
contact rows. Python and AVX-512 replays from the contact agree on
the report, lock and both single-site interventions. The full
preparation, all larger n and infinite silence rely on the Lean proofs.
