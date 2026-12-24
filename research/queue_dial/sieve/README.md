# One binary comparison stream and one startup marker

The downstream controller now receives **one bit per packet** and
a one-time activation marker. A chain of adjacent filters uses this
stream to choose both queue operations. It requires neither a separate
head channel nor a first-visit bit. A halt answer starts at the
selected filter and travels straight back to the fixed receiver.

[Result](../../../Rule30/QueueDialSieveResult.lean) proves that this
external receiver reports exactly once if the compiled CM2 instance
terminates, and never otherwise. If n commands precede exhaustion,
the signal arrives 6n ordinary ticks after the [Ridge](../ridge/README.md)
selection time. The delay is the query's round trip to site 3n.

**The increasingly powerful reader is external.** Its binary packets
come from the [Kite comparison network](../kite/README.md), which
uses distributed state outside the automaton. The downstream chain
has finite memory at each site but reaches arbitrarily many sites.
The phase bits it retains temporarily can encode the entire queue.
No raw Rule 30 halt pattern follows from this construction.

## Packet source

Use a single one at −B on blanks, for B = body(input). Take the
stationary receiver's first high as time origin. The scout sends
its comparison bit even before activation. At relative ordinary
time 6A for each positive integer A write A = 2ⁱ(2k + 1). The
incoming bit is one exactly when i is divisible by three. All other
ticks carry no pulse, distinct from a zero pulse.

The first high also launches a chase. Contact with the scout returns
the activation marker at relative tick 6B. Wait for the second pulse
after that marker and start the first tag. [Opening](../../../Rule30/QueueDialSieveOpening.lean)
proves the binary stream and activation timing. The stream is common
to all inputs after aligning on the first high. Only the position of
the marker within it depends on the input.

## Recovering the operation locally

Filters have phases 0, 1 and 2 repeated along the line. On an arrival
let z₀ be its bit and zⱼ the j-th prior arrival. A missing history
slot is distinct from either bit. The filter's pass condition is

| Phase | Forward if |
|---|---|
| 0 | z₀ or z₂ equals zero |
| 1 | This is the second arrival, or any of z₀, z₂, z₄, z₆ equals one |
| 2 | z₀ or z₂ equals one |

Apply the **next** phase's test to z₀, z₂, z₄, … as well. An
arrival passing the first test and failing the second is marked.
[Gate](../../../Rule30/QueueDialSieveGate.lean) proves the first
test picks even arrival numbers. The second isolates multiples of
four among them. Marks therefore pick arrival numbers congruent to
two modulo four. [Slots](../../../Rule30/QueueDialSieveSlots.lean)
bounds the history by twelve earlier binary arrivals per filter.

A query moves one site per tick until it finds a mark. At the marked
station, [Head](../../../Rule30/QueueDialSieveHead.lean) proves the
following three cases cover every reachable command.

| Marked station | Action |
|---|---|
| Phase 2 | Pop a one |
| Phase 0, fewer than two prior arrivals | Return a halt signal |
| Phase 0, at least two prior arrivals | Pop a zero |

A live return carries the bit to the controller, which now chooses
the corresponding appendant. At each write the tag turns at the
first unused station. Phase 1 there identifies the empty-tail case.
The [same local waits](../ridge/README.md) give every command time.

## Verification

```sh
lake build Rule30.QueueDialSieveResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_sieve
python3 -m research.queue_dial.sieve.queue_dial_sieve
```

The replay logs **returns** at the origin. For input `1` and rule
`0`, it checks all 787 physical rows through the halt return. The
one comes back at tick 102, the generated zero at 774 and the alert
at 786. At tick 785 that alert is still in flight. Rules `01, ε, ε`
and `10, ε, ε` each halt at tick 6,168 after different head returns.
Each longer run cross-checks 103 full rows with the native runner.
A separate test gives identical binary streams to several controllers
and changes only the activation marker.
