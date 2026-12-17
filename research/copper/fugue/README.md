# A stationary verifier for the eight-phase interpreter

[Fugue.fixed](../../../Rule30/CopperFugueResult.lean) handles every two-counter
program and input through the [fixed eight-rule compiler](../../../Rule30/DoubleRelayBobbinTrackLatchFixed.lean).
Give the encoder its true compiled tape and a **proposed finite transcript**.
On the ordinary Rule 30 orbit, watch site 2 for two consecutive zeros,
starting at tick zero.

* A report occurs exactly when the proposal lists the true sequence of
  queue heads through a return to the terminal phase-zero singleton.
* Every incorrect proposal preserves an eleven-tick clock forever.
  On a nonhalting program this holds for **every** proposal.
* On a halting program the shortest valid proposal is unique. The complete
  [accepted language](../../../Rule30/CopperFugueLanguage.lean) consists of it followed
  by zero or more copies of the fixed forty-bit word below.

```text
10000000 00100000 00001000 00000000 00100000
```

No command clock, position search, tape comparison or deadline is used
by the observer. A fresh proposal needs a new initial patch. The missing
step is to generate or search the proposals autonomously on one orbit.
The existential certificate therefore leaves universality open.

## One fixed table of word pairs

Split the proposed word W into eight-bit blocks. Each of the 256
[tile types](../../../Rule30/CopperFugueTile.lean) has its own eight bits on top.
Its bottom concatenates the fixed appendants for the positions whose
bits are high. Every block starts at phase zero. Write E(W) for the
concatenation of all bottom words.

| Upper string | Lower string |
|---|---|
| W followed by `10000000` | Literal input u followed by E(W) |

The [prefix lemma](../../../Rule30/CopperFuguePrefix.lean) proves that if the
queue never empties, W followed by a proposed final tape equals u
followed by E(W) precisely when the entire proposed history and final
tape are correct. The true eight-phase interpreter never empties. Its
halt is a recurring computation. The first mismatched head cannot be
repaired by any choice of later blocks.

## One physical row

The [encoder](../../../Rule30/CopperFugueInput.lean) stores the tape with a
two-bit prefix code per bit and a zero end marker, then appends the
literal proposal. The patch constructor uses a [fixed pair of periodic
tails](../../queue_dial/seal/README.md), one 143-cell western background and a
blank eastern background. It places the real program and tape at the
east end. [Unique parses and transition durations](../../../Rule30/CopperFugueAuthentic.lean)
hold on the moving execution for every command, on correct and incorrect
proposals alike.

For each string independently, interpret it as little-endian binary with
an extra high one. Each number selects two [disjoint mask sites](../loom/README.md).
The encoder takes the maximum station only to locate the moving queue
beyond both masks. It never compares the strings for equality, simulates
the tag system or evaluates the target program. The prescribed field
can be prepared backwards from these masks.

Let K be the number of proposed commands, P the moving-clock period
determined by the table and input width, and U = P·2ᴷ. The field appears
at tick S = 429U. Each address a places its mask at station
`3·(17U+a)+2`. Ten ticks later an actual AND bit decides equality. A
mismatch blocks all future reports. On equality the first double zero
ends at `S+50+572·station`.

[Fugue.clocked](../../../Rule30/CopperFugueResult.lean) shows that **both zeros
arrive strictly during the genuine terminal write** from command K
to K+1. The AND bit precedes the launch. On a separate diagnostic run,
flipping just this bit suppresses the station forever and invalidates
every parse at the original terminal and subsequent command dates.
The [shared bit](../../../Rule30/CopperFugueShared.lean) participates in both
histories. The candidate masks are supplied at initialization. There
is no claim that the running interpreter generated those masks.

## Checks

```sh
lake build Rule30.CopperFugueResult
python3 -m unittest discover -s tests -p 'test_copper_fugue.py'
```

The [independent checks](../../../tests/python/copper/test_copper_fugue.py) replay all 256
tile types on three small tables, genuine and corrupted transcripts,
the timing inequalities and short physical mask experiments. The full
fixed interpreter and unbounded silence are handled by the Lean proofs.
