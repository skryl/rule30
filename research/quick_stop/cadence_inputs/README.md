# Two independent write selectors in one Rule 30 installation

[Keep two pairs](https://rule30.computer/#circuits?demo=growth&mode=cadence&t=91) · [Watch the halt](https://rule30.computer/#circuits?demo=growth&mode=cadence&word=0000&t=120) · [Prevent it with one edit](https://rule30.computer/#circuits?demo=growth&mode=cadence&word=0000%2FX&t=120)

All sixteen four-bit inputs `abcd` use the same [Cadence head and
clock](../cadence/README.md). A new input format separates **both**
write-selecting bits from the precomputed support. With a and c
fixed, every cell except 35 and 43 is identical across all four
possible choices of b and d.

* Set site 35 to b. That value appears at site 30 on tick 30.
* Set site 43 to d. That value appears at site 30 on tick 74.
* Once initialized, evolve ordinary Rule 30 without edits.
  Watch site 3 for the five-sample alarm `11101`.

For the table `(ε, 01)`, a and c are discarded. A high b or d
appends 01. Both writes can occur on one orbit.

| b | d | Queue at 91 | Subsequent queues | Physical report |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | ε | Halted | Exactly once, ending at 120 |
| 1 | 0 | 01 | 1, 01, 1, … | Never |
| 0 | 1 | 01 | 1, 01, 1, … | Never |
| 1 | 1 | 0101 | 101, 0101, 101, … | Never |

The first empty frame for `b=d=0` starts at 88. Its contact is at 91.
All other cases have an uninterrupted rhythm at site 3 forever.
On all live runs, site 27 at contact 9 and every later contact
distinguishes the one-pair and two-pair cycles. The earlier
[full queue reader](../../../Rule30/QuickStopCadence.lean) works unchanged.
It uses bounded lookahead in four columns. Only the alarm column
is needed for detection.

## What the encoder knows

An AVX512 search chose four support words by testing all selector
settings against their desired source behavior. The support used
for a given input depends only on **a and c**, even though the
offline search evaluated the outcomes for b and d. Preparation
does not evaluate the outcome or look up a support using b or d.

| a | c | Sites 1 through 56 with b and d low |
| ---: | ---: | --- |
| 0 | 0 | `0xb08a5b6dea5a8e` |
| 0 | 1 | `0x488318ce0a5a8e` |
| 1 | 0 | `0x19f08100fa5a8e` |
| 1 | 1 | `0x66fae3e26a5a8e` |

Use the least significant bit at site 1. Add b times 2³⁴ and d
times 2⁴². Continue east with zeros and use the usual
[western field](../free/README.md). Sites 40, 35, 32, 43 initially
read `abcd`. Site 28 also carries the complement of a. Site 40
is too far from site 31 to cause its reading at tick 3.

## Change a decision during a run

Three separate experiments alter **only site 30 at tick 30**.
That is the actual head on the first write command. The readout
immediately changes only its head. The two remaining bits stay the
same. At tick 44 the altered orbit implements the next state of
the opposite branch and all of its subsequent steps.

| Unmodified input | Tape at tick 30 before → after | New result |
| --- | --- | --- |
| 0000 | 000 → 100 | Switch from a halt at frame 88 to one pair forever |
| 1001 | 001 → 101 | Increase from one recurring pair to two |
| 1111 | 111 → 011 | Decrease from two recurring pairs to one |

The first experiment prevents the site-3 alarm that would have
ended at 120. All three altered trajectories keep the original
clock rhythm forever. These tests use separate copies.
The lookahead reader is applied afresh from the changed contact.
The sixteen ordinary runs use no changes after initialization.

## Checks and limits

The [layout](../../../Rule30/QuickStopCadenceInputs.lean) proves the
independent sites and every initial certificate.
[Reading](../../../Rule30/QuickStopCadenceInputsRead.lean) verifies all
four original bits at their contacts.
[Result](../../../Rule30/QuickStopCadenceInputsResult.lean) proves the
halt equivalence and recurring states.
[Edit](../../../Rule30/QuickStopCadenceInputsEdit.lean),
[Branch](../../../Rule30/QuickStopCadenceInputsBranch.lean) and
[Causal](../../../Rule30/QuickStopCadenceInputsCausal.lean) verify the
three separate interventions.

```sh
lake build Rule30.QuickStopCadenceInputsCausal
python -m research quick_stop_cadence_inputs --edits
python -m unittest discover -s tests -p test_quick_stop_cadence_inputs.py -v
```

This removes support dependence on both write choices for four-bit
tapes. The two other input bits still select support. No construction
for arbitrary input lengths or for a universal program follows.
