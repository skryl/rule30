# Physical retry after a busy receiver

A Rule 110 result starts a repeating Rule 30 sender. Its first active
packet reaches a **busy** receiver and produces no alarm. The same
packet reaches the same receiver again. This time it is **ready** and
the alarm fires. One unchanged controller repeats the interaction
forever. A second input differing by one site stays silent forever.

There is no programmed count of missed visits. A Rule 110 gate
computes the receiver status from the returning register each time.
Both the packet and the status contribute to the next physical state.

## One ordinary orbit

At tick zero sites 21 through 23 hold `C, !B, !A`.
The same western controller works for all eight triples and has an
eventually periodic exterior. Every site east of 23 is free. With a
blank eastern field the whole family uses two fixed periodic
backgrounds.

At tick 14, site 13 holds `v = R110(A,B,C)`. The new contact and
the three cells to its right read `v,1,1,1`. After ten more ticks,
sites 8 through 10 hold three literal copies of v. The active case
is v = 0.

Let `P = 13367`. The following events occur at the listed ticks
plus `Pk` for every nonnegative visit index k.

| Tick | Sites | Event |
|---:|---|---|
| 24 | 8…10 | Sender receives a physical three-cell register |
| 37 | 2 | New busy bit, computed by Rule 110 on those cells |
| 37 | 3…6 | Actual packet, identical on both active visits |
| 41 | 0…2 | Receiver has consumed the busy bit and packet |
| 1,144 | −5,043…−464 | Fixed alarm word precisely on acceptance |
| 13,391 | 8…10 | Register ready for the next visit |

The first and last rows overlap successive visits. All bit strings
below are in order of increasing site.

| State | Sender | Busy bit | Packet | After receipt | Alarm | Next state |
|---|---|---|---|---|---|---|
| Busy | 000 | 1 | 1100 | 001 | No | Ready |
| Ready | 011 | 0 | 1100 | 000 | Yes | Busy |
| Quiet | 111 | 1 | 0110 | 011 | No | Quiet |

The common sender command is 254439 over 19 cells for 13 ticks.
The common receiving command is 10 over six cells for four ticks.
Then the same `0213` table and an eastbound shuttle regenerate the
next sender. The busy transition consumes a real packet and changes
the next state. In particular the first opportunity at tick 1,144
passes in silence and the next at 14,511 reports.

At contact times, **0110 at sites 2…5** is equivalent to acceptance.
The quiet branch has 0110 one site to the right. Recognition at
every ordinary tick uses the longer alarm below.

## Exact all-time test

Read the 4,580-cell [stationary alarm](../station/README.md)
starting at −5,043. Alternatively read 4,096 consecutive values of
site −948, checking every possible start. Each test succeeds
**if and only if** the physical source cell at tick 14 is low and
the start time is

```text
14,511 + 26,734k      for some k ≥ 0.
```

The dates describe the result of the test. The detector never selects
a phase or schedules the retry. The proof covers every candidate,
including initialization, the first missed visit, all later gaps
and the entire quiet orbit.

## Causal checks

Each intervention is a separate diagnostic. Ordinary execution uses
no edits.

* Reverse only site 13 at tick 14. All future alarm outcomes switch
  to the opposite source result.
* Reverse only site 2 at any active arrival. The four-cell packet is
  unchanged, while the immediate acceptance decision is reversed.
* Reverse only site 3 at any active arrival. The interaction enters
  the quiet state and both detectors stay silent forever. Even an
  edit on a busy visit prevents the later retry.

## Proof and replay

* [Mint](../../../Rule30/MovingReelMint.lean) and
  [MintControl](../../../Rule30/MovingReelMintControl.lean) certify the source
  gate, its generated command cell and the consumer.
* [Retry](../../../Rule30/MovingReelRetry.lean),
  [RetryFlight](../../../Rule30/MovingReelRetryFlight.lean) and
  [RetryLoop](../../../Rule30/MovingReelRetryLoop.lean) prove the common
  receiving transition, the shuttle and all later visits.
* [RetryLamp](../../../Rule30/MovingReelRetryLamp.lean),
  [RetryDetector](../../../Rule30/MovingReelRetryDetector.lean) and
  [RetrySource](../../../Rule30/MovingReelRetrySource.lean) establish the
  two detector equivalences and a shared periodic exterior.
* [RetryPackets](../../../Rule30/MovingReelRetryPackets.lean) and
  [RetryLetter](../../../Rule30/MovingReelRetryLetter.lean) identify the
  physical packet, status computation and three distinct receipts.
  [RetryVeto](../../../Rule30/MovingReelRetryVeto.lean) and
  [RetrySwitch](../../../Rule30/MovingReelRetrySwitch.lean) prove the edits.

```sh
lake build Rule30.MovingReelRetryLetter
make orbit_fast preload_fast
python3 -m research moving_reel_retry --turns 12
python3 -m research moving_reel_retry 000 --status 0
python3 -m research moving_reel_retry 000 --packet 0
python3 -m unittest discover -s tests -p 'test_moving_reel_retry.py'
```

The [native runner](moving_reel_retry.py) materializes an extra turn
for the light cone. It replays the orbit from one row, checks every
arrival, samples the spatial alarm at opportunities and scans the
full sensor column for the temporal word. In twelve AVX-512 visits
the active source `000` reported at ticks 14,511, 41,245, 67,979,
94,713, 121,447 and 148,181. Source `001` produced no report.

This receiver retains three states. The demonstrated source is a
real local Rule 110 computation. The remaining bridge must cause
the corresponding activity from the emptying of an unbounded cyclic
tag queue while keeping every live computation silent.
