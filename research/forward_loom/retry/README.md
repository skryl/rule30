# Retry connects an empty queue to a rearming oscillator

On one unedited Rule 30 orbit, a stationary four-cell sender issues
**0110 on every empty return**. A receiver with an independent repeating
schedule can miss arbitrarily many copies. Its first open contact after
exhaustion starts both alarms. Each later open contact accepts again.
The nonhalting branch stays silent at every ordinary tick.

## Sender and receiver

Retry uses the [Bobbin](../../forward_loom_bobbin/overview/README.md) cyclic tag system with
appendants `10000, 00100, 01000, 0, 00110`. Let

* P = `10000`, X = `01000`, W = `00001`
* n = 5d + 8, H = n + 1, K = 5H + d + 1
* T = 86,009 ordinary ticks per five tag commands.

The initial tapes PⁿX and PⁿW have the same length. PⁿX renews itself
after two passes. PⁿW generates a different daughter, drains and first
empties at command 5K = 26n + 22. At time T k, sites 4 through 7 in
increasing order read `0110` exactly when the tape after 5k commands is
empty. Only these return times are qualified as transmissions. The
detector equivalences below cover **all times**.

The schedule p(k) controls listening. For each of three cursor operations
there are two implementations of exactly the same nine-state transition.
Each uses seven stationary [Holly](../../hidden_tile/holly_nine_return/README.md)
instructions of 12,287 ticks. The first listening instruction can drive
a signal to site −869. The other instructions have shorter launch
preludes and stay quiet there.

| Operation | Listening | Closed |
| --- | --- | --- |
| Wait | 5 1 2 23 0 0 1 | 1 8 20 8 2 23 25 |
| Pass boundary | 5 4 3 6 6 0 4 | 16 23 8 3 23 4 8 |
| Drain | 5 2 3 0 3 23 16 | 16 16 16 16 16 16 16 |

Opcodes 16 and 23 come from Bobbin. Opcodes 20 and 25 use the alternate
landing with one and four preliminary spins respectively. The schedule
forms part of the initial western control. It never reads the source
branch or learns when it will empty. `Loop.common` supplies one pair
of eventually periodic exteriors for every initial mode at fixed size
and periodic schedule. The sender registers return autonomously even
on closed contacts.

## Exact physical observations

For t = T k + 952 these are actual cells of the trajectory.

| Condition | Site −869 at t | At t + 8 | At t + 486 | Alarm at t |
| --- | --- | --- | --- | --- |
| Closed, any packet | 1 | 0 | 0 | No |
| Open, occupied | 0 | 1 | 1 | No |
| Open, empty | 0 | 1 | 0 | Yes |

`Loaded.connected` proves that the fixed spatial marker at an arbitrary
tick is equivalent to a transmission at T k with a low receiver cell
952 ticks later. The spatial marker is the 4,580-bit Holly word at
−4964 through −385. The vertical alternative uses 4,096 successive
readings at −869, dated by its first bit. `Loaded.alarm` proves both
predicates equivalent to

    ∃ k, t = T k + 952 and p(k) is open and the queue at command 5k is empty.

For a listening period N, any live reference has period T H N at −869
(a valid period, possibly nonminimal). On the halting trajectory the
sensor differs from that reference **only** by losing the high exactly
486 ticks after each alarm. `Loaded.heartbeat` proves the converse.
The reference is useful for the proof and is unnecessary to detect
the spatial marker on the orbit.

## Repeated attempts

`Loaded.delivery` gives the exact first acceptance for any schedule
with arbitrarily late openings. Every empty return before that success
presents the literal packet to a closed receiver. `Loaded.infinitely`
gives deliveries beyond every time bound. If all contacts stay closed,
there is no receipt.

An explicit family `wheel d m` opens at k ≡ d modulo G = H (m + 6).
At k = d the queue is still live. On PⁿW the next opening at k = G + d
accepts after exactly H m + n missed copies. PⁿX sees the same gate
sequence and no alarm. This ordinary trajectory requires no intervention.

## A separate erasure diagnostic

Changing only site 5 from one to zero at an open empty return changes
`0110` to `0010`. `scrubbed` checks its return to a quiet route after
39 ticks for any further eastern suffix. At a drain contact,
`muted` and `rearmed` prove the lost alarm and the restoration of the
original protected state and western control for the next return.

A fault mask can select any subset of open drain contacts, including
infinitely many, and applies the edit only if the packet is present.
`Loaded.cut` specifies the exact site change. `Loaded.change` and
`Loaded.cancel` characterize all altered sensor readings. `Loaded.spatial`
and `Loaded.vertical` prove the original all-time alarm equivalence with
availability replaced by open and unerased. This includes windows that
cross an edit. On a nonhalting input the mask makes no changes.

For the explicit wheel, `Loaded.lost`, `Loaded.repeated` and
`Loaded.arrives` cover the loss of the first r transmitted open copies
for any r. The next copy succeeds at T (G + d + r G) + 952. Faults
model external interventions for a causal experiment. They play no
role in the unmodified construction.

## Reproduction

```sh
python -m unittest discover -s tests -p test_forward_loom_retry.py
python -m research forward_loom_retry w
python -m research forward_loom_retry x
python -m research forward_loom_retry e --gate 101 --blocks 3 --erase 0 --raw
python -m research forward_loom_retry w --gate 100000000 --blocks 64 --erase 54 --raw
```

The short raw example starts empty, loses the first high, misses a
closed return and succeeds at tick 172,970. The long command starts
with a nonempty tape. It sends at blocks 46 through 63, loses the
open copy at 54 and accepts at block 63, tick 5,419,519. Use the
native preload and orbit executables for raw replay. It builds one
finite light cone, checks every register return, the four-cell word,
the rejoin after each erasure, the full sensor window per block and
the spatial word at every instruction anchor. Lean supplies the
unbounded and between-anchor guarantees.

This construction retains Bobbin's restricted tape family. Repeated P
records share a representation through the cursor. The control period
may grow with input size. The transmitted `0110` is a physical encoding
of an empty register. It is distinct from a four-bit Siren appendant
traveling independently through a general queue. The sender and
receiver are connected here through one stationary return, whose
western schedule includes availability. General queue storage, arbitrary
transport delay and universality remain open.
