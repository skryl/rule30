# Pin reads one arbitrary Rule 30 cell

Pin physically connects one chosen moving sample to a stationary oscillator at site 2. A high breaks the heartbeat. A low leaves it intact forever. The decision works for **every possible continuation east of the sampled cell**.

The [Penta connection](../../../Rule30/PentaContact.lean) accepts genuine empty visits of a running queue, including visits after an arbitrary number of generated commands. Choosing one visit and preparing for it still requires external work. Each different appointment gets a separate initial row.

## The local circuit

At tick `T`, the nine sites immediately west of a sample at `A` carry `011011110`, in increasing site order. The periodic Flare background continues to their west at phase 83. There is no blank corridor requirement. The [finite transition proof](../../../Rule30/FlarePin.lean) tracks possible ten-bit windows while allowing either bit to enter from the east on every tick.

| Sample | After contact | Result |
| --- | --- | --- |
| 0 | Eight ticks to a protected boundary | The site-2 heartbeat continues forever. |
| 1 | Sixteen ticks to a westbound wave | The first vertical `00` ends at site 2 on tick `T + 2A − 3`. |

The [intervention theorem](../../../Rule30/FlarePinVeto.lean) flips only the input bit at contact and proves the eventual report is reversed. This checks that the sampled cell controls the outcome.

## Installing the receiver

Choose `A ≥ 32T + 22` with `38 + A + 39T ≡ 92 (mod 143)`. [Pin.connect](../../../Rule30/FlarePinCopy.lean) translates the source so the sample lands at `A`, then solves the western initial strip backwards. The strip calculation uses two rays of the source for ticks strictly before `T`. The right-hand portion of the source remains unchanged in the translated coordinates for every tick.

For the [Penta empty tap](../../penta/visits/README.md), the [same external reader](../../../Rule30/PentaContactRun.lean) still visits all earlier heads and empty taps on the mounted row, including their retries. The left tail is periodic Flare and the right tail is zero. [Contact.compiled](../../../Rule30/PentaContactFamily.lean) proves that a compiled two-counter program halts exactly when every sufficiently late appointment, at every retry, triggers the corresponding installation. [Contact.beat](../../../Rule30/PentaContactMark.lean) also accepts a generated mark selected from a weighted queue prefix.

## What is still external

The reader computes the sample time, location and receiver preparation. In fact [Contact.disclosure](../../../Rule30/PentaContactDate.lean) proves that for known command `n`, panel period `P` and retry `k`, the appointment time itself reveals whether the tape is empty.

```text
empty  iff  T ≤ 1 + P × (4 + 8k) × 2^(3n)
```

Thus a real causal connection and a real stationary alarm are available for an appointed visit. The open step is to trigger that alarm at an unknown halt time in one initialization, without externally choosing or precomputing a winning visit.

## Reproduce

```sh
python -m research flare_pin --raw 0 --command 0
python -m research flare_pin --raw 0 --command 1
python -m unittest discover -s tests -p test_flare_pin.py
```

The runner regenerates the 26 transition sets and simulates small raw binary queues with the five-rule table supplied to the reader. It uses the short test header. A one-bit raw tape is smaller than a compiled Penta digit. These examples exercise the physical connection, while the arbitrary compiled-input result is in Lean.

| Input | Visit | Contact | Site | Normal first `00` ends | Flipped first `00` ends |
| --- | ---: | ---: | ---: | ---: | ---: |
| `0` | 0 | 1,025 | 33,009 | None through 67,040 | 67,040 |
| `0` | 1 | 4,097 | 131,419 | 266,932 | None through 266,932 |

The second appointment sees the tape after the first command consumed its zero. The two rows differ in their preparation.
