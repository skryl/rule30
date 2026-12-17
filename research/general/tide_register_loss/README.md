# Repeating a request over a lossy stationary port

The [Register](../tide_register/README.md) has a fixed eight-cell input at sites
33 through 40. It receives one transmission every 22 ticks. A
transmission can be completely erased. The receiver ignores idle
traffic and reports at site 6 exactly **101 ticks after the first
request that gets through**, even when transmissions continue.

This is an externally driven receiver. A [separate theorem](../../../Rule30/TideRegisterPassive.lean)
proves that a free Rule 30 orbit obeying this exact interface cannot
deliver a request. An autonomous design has to change the coupling.

## Input and output

Use the live [Watch](../tide_watch/README.md) row through tick 374. On ticks
`385 + 22n` choose one of three actions after the ordinary update.

| Action | Sites 33 through 40, left to right |
|---|---|
| Erased | Leave all eight cells untouched |
| Idle | Write 10101011 |
| Request | Write 00101011 |

The two delivered words differ only at site 33. At every other tick
these cells evolve normally. Beginning with tick 375 arbitrary changes
at sites 42 and higher are permitted, including changes every tick.
[The link definition](../../../Rule30/TideRegisterLink.lean) keeps those
conditions explicit. It also gives a canonical simulation with no
extra eastern changes.

Sample site 6 continuously from initialization. The first occurrence
of the vertical word **101001** ends at tick `486 + 22n` if the first
surviving request is number n, with visits numbered from zero.
If none survives, site 6 repeats **0000000000100101010101** forever.

For instance, send a request every lap and erase the first 19.
At tick 803 the port already holds **10101011**, so the first surviving
request changes just one cell, site 33. Further copies arrive at 825,
847, 869 and 891. The first mark still ends at **904**.

## What the proof guarantees

* [Before contact](../../../Rule30/TideRegisterView.lean), idle words and
  erasures preserve the 2,104-state oscillator invariant. In the
  ready phase the raw level of site 33 is high.
* [After contact](../../../Rule30/TideRegisterRetry.lean), 376 possible
  prefixes cover 102 consecutive ticks. Each transition accepts either
  eastern neighbor. After 22 ticks the proof includes all three choices
  for the next transmission. By 44 ticks the necessary prefix has
  shrunk to sites 6 through 32. No later input can affect the answer.
* [The marker proof](../../../Rule30/TideRegisterReceipt.lean) handles
  arbitrary infinite sequences including later idle words following
  a request. It needs no delivery guarantee to identify the first
  successful contact.
* [The repetition theorem](../../../Rule30/TideRegisterLoss.lean) assumes a
  sender that continues requesting once active and a channel with
  deliveries arbitrarily far in the future. The mark occurs iff the
  sender ever requests. If at least one packet in each run of
  `d + 1` visits gets through, a request starting on visit n is
  reported between ticks `486 + 22n` and `486 + 22(n + d)` inclusive.

The fairness assumption permits arbitrarily long strings of erasures.
It rules out losing every packet after some date. No protection
against a partially corrupted word is claimed.

## Where autonomy fails

The first surviving request forces a transition that would leave
site 33 high to produce a low instead. [Lean verifies](../../../Rule30/TideRegisterPassive.lean)
that if the free update of that site is always respected at visits,
this interface must remain silent. Changing only the arbitrary region
at sites 42 and higher cannot supply the missing event. A future
physical connection needs a different reachable state or corridor
through this boundary. The sender and delivery assumptions here are
not a halting construction for a general program.

```sh
make orbit_fast
python -m research tide_register_loss
python -m research tide_register_loss --noise --wire 0--111-001
python -m unittest discover -s tests -p 'test_tide_register*.py'
lake build Rule30.TideRegisterPassive
```

In the replay, a dash means complete erasure. The packed calculation
compiles external writes to individual flips. The raw runner checks
each pre-contact word and the entire site-6 trace independently.
