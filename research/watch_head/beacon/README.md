# An active word at both ends of a queue

An arbitrarily long word now participates in **recurring physical
writes** on the same orbit as the [four-entry queue](../rom/README.md).
The word survives every recognized command. A single moving gate
can recover all of it over time. Even a single write at that gate
depends essentially on every bit.

One fixed pair of tables gives a concrete effect. For each input
length n and each position k below n, two inputs differing just at
k give different outcomes. One queue drains. The other grows without
bound. Both inputs have a final one in addition to the n data bits.

The new timing rule works directly on the **binary width** of the
current row and on physical program bits. Its stream operation needs
at most nine bits of lookahead. Measuring that width, converting it
to binary, waiting the resulting delay and restarting at the right
entries still require an external observer. Neither unrestricted
pattern detection nor Turing universality follows.

## Replay

```sh
make orbit_fast
python3 -m research watch_head_beacon --steps 3
python3 -m research watch_head_beacon --tag 01 --steps 2
python3 -m research watch_head_beacon --tag 10101 --trace-only
python3 -m unittest discover -s tests -p test_watch_head_beacon.py
lake build Rule30.WatchHeadBeaconGrowth
```

The first two commands use the same program and the same initial
queue, a single one. The high table appends one at phase zero. All
other entries are empty. These are native AVX-512 replays of finite
prefixes, including the selector near the program and its duplicate
at the distant edge. Times are ordinary ticks from installation.

| Active word | Tick | Head | Bank | Output | Next tick |
|---|---:|:---:|:---:|:---:|---:|
| 00 | 0 | 1 | high | 1 | 7507456 |
| 00 | 7507456 | 1 | low | empty | 7622144 |
| 00 | 7622144 | empty | low | — | — |
| 01 | 0 | 1 | low | empty | 3584 |
| 01 | 3584 | empty | high | — | — |

The [replay](watch_head_beacon.py) checks the physical cones at the
two ends independently. The [tests](../../../tests/python/watch_head/test_watch_head_beacon.py)
also recover all 62 nonempty words through five active bits from the
single highest tap, check simultaneous writes and check the binary
timing rule for mixed heads, suffixes, payloads and scales.

## An indefinitely active word

In moving coordinates ray j at tick t means physical site j+t.
Rule 30 on these rays has the update

```text
x[j] ← x[j] XOR (x[j+1] OR x[j+2]).
```

Let z be the active word of length n. Place a prepared
[fanout](../../../Rule30/Fanout.lean) prefix of width W with left edge at
−D. Here D is the least power of two at least both W+5 and
2^(n+1). The prefix uses the preceding phase of z. A one just
beyond it is a sentinel. Above that come zeros up to a source at
−2, a zero at −1 and the [two-bank socket](../emitter/README.md)
starting at zero. No input archive is needed in the upper bank.

At seed age T the leftmost one is at L=−D−2T. Tap i is at
r=L+tap(i), with first offsets 3, 8, 29, 400 and 87867. At age
one the tap values are exactly z. At every age ray r−1 is zero.
Consequently the update at r−2 is

```text
new x[r−2] = x[r−2] XOR x[r].
```

The result occupies the new position of the very same tap. It
controls the write at r−4 one tick later. The guards and handoffs
hold simultaneously at every tap, for all future times, with no
timing observer involved.

Tap i complements after 2^i ticks. Its next 2^i decisions therefore
determine its entire periodic time column. Its preceding column is
zero. In coordinates relative to the moving left edge, knowing two
columns allows reconstruction of the next one to the left by

```text
x[j−2,t] = x[j,t+1] XOR (x[j−1,t] OR x[j,t]).
```

This recovers the first i+1 active bits at the start of the sample,
including through repeated use. The decoder takes a tap index and
the actual observed decisions. There is no pair-specific preparation.

## A single write with all bits essential

Let z=u followed by bit a. At the last tap the very first result
after age one has the form a XOR C(u). For every k, C on k-bit
words has **odd truth-table parity**. Over the first 2^k updates
the XOR of all changes equals the change of the last tap, which
is one. Splitting the orbit in half pairs each prefix with its last
bit complemented. Recursing through the lower bits shows that this
XOR is exactly the truth-table parity of C. Ignoring any argument
would force even parity by pairing assignments that differ only on
that argument.

In particular every argument has a pair of witnesses. The witnesses
can differ from one argument to the next. They differ at one logical
bit, and the corresponding encoded finite patches may differ in
many cells.

## Two copies and two tables

Choose the first Q of the form 32 × 16^k that exceeds D/2 and
returns the reference rays from −D−4 through zero. The reference
has the ordinary alternating positive exterior. The negative
dynamics agree with the actual socket. Triangularity gives a finite
bound on the search. Q is divisible by 2^n and is 2 modulo 30.

At each age Qs+1, every active bit appears again at two places.
One copy has moved with the far left edge. The other is at the same
rays as at age one. The first high ray starting at −5 and scanning
to the left is the near sentinel M. The highest near tap is at M−3.
The two copies agree through the next two writes at M−5 and M−7
and their remote counterparts.

Start at a recognized entry. The first time any of rays 0, 712 and
713 is high is either now or one tick later. The choice is one tick
later precisely for a one head at a phase enabled by the mask tile.
The gate result **one tick after this first hit** selects the bank.
Both candidate results are physical writes. At every active width
of at least two, all four possible ordered pairs of responses are
realizable. Changing the mask changes which write is read. The
upper tiles have the same drive on the lower rays, so the mask
itself does not causally control those writes.

The selected bank supplies an end signal and two counts in parallel.
A fixed active word gives a conventional four-entry cyclic tag system
with the corresponding choice of bank in each phase. Identical banks
implement the same table on every input. The two settings of a given
input can also select genuinely different programs.

A separate encoding stores the input itself in the active word.
Prefix each bit b by a one, terminate with a zero, and prepend a
mode bit. In this self-delimiting family, **two entire lower
half-lines can agree at any pair of ages only for equal inputs,
modes and ages**. The edge gives a common phase through
−L/2−1, since D/2 is a multiple of 2^n. The shorter active prefix
is invertible under that phase. Its delimiter then forces equality
of both inputs. This eliminates the common lower orbit up to time
shift. It does not imply different languages of unrestricted words.

## Finding the next entry

At phase index j with current queue w, the launch rank is
32^j × (body(w)+1), using the five-bit digits of the
[ROM](../rom/README.md). If L is the leftmost one on this row, the
binary half-width N=(−L−2)/2 is

```text
D/2 + Q × 32^j × (body(w)+1).
```

Its first one from the low end is the D/2 padding bit. The next
one starts the first digit. Neither Q nor j has to be decoded.

For a nonempty queue, read the half-width from low to high. The
following emits the delay in ordinary ticks, also low bits first.

1. Emit zeros through the first one and all the following zeros.
2. Copy the second one and invert the next four bits.
3. If four bits of width remain, discard them and copy the fresh
   count from the chosen bank up to its end signal.
4. Otherwise emit a zero per width bit until only nine remain.
   Discard those nine and copy the surviving-suffix count instead.

The second step writes the low five bits of the pop delay at the
proper scale. The last steps position the append delay either three
or eight places below the highest bit of N. The pieces never overlap.
For example, 00 in the replay gives N=242184. The input
`000100000100110111` and the physical fresh count 458 yield
`00000000011100010100111000000`, or 7507456 ticks. Strings here
are written low bit first.

This is a sequential rule on a supplied binary measurement. The
queue can grow without bound, so neither the measurement nor the
resulting wait is of bounded size. The observer still selects a
successor from the orbit.

## A fixed program with opposite outcomes

Use an all-zero mask and make the queue and the active word both
equal to u followed by one. At every phase the low bank appends
nothing and the high bank appends two ones. Here the first hit is
always immediate and the first written bit selects the bank. It is
the complement of C(u). A zero result drains the queue. A one
result doubles the number of ones in the initial pass, erasing the
zeros. Thereafter every command adds one symbol. At those commands
the active word remains intact and the chosen bit is still present
at both ends. The parity argument gives the claimed pair for every
position of u.

The active word has finite size fixed on installation. It evolves
between launches and returns at each launch. The construction has
yet to store a computed result in that word across launches. The
source for this last example is decidable.

## Proof map

[WatchHeadBeaconGrowth](../../../Rule30/WatchHeadBeaconGrowth.lean) imports
the whole proof. The main results in `Rule30.HeadBeacon` include

* [Edge](../../../Rule30/WatchHeadBeaconEdge.lean) and
  [Bus](../../../Rule30/WatchHeadBeaconBus.lean) prove the physical updates,
  simultaneous returns and sensitivity. [Serial](../../../Rule30/WatchHeadBeaconSerial.lean)
  proves single-tap recovery for arbitrary depth.
* [Clock](../../../Rule30/WatchHeadBeaconClock.lean),
  [Board](../../../Rule30/WatchHeadBeaconBoard.lean) and
  [Header](../../../Rule30/WatchHeadBeaconHeader.lean) establish the repeated
  duplicate writes. [Key](../../../Rule30/WatchHeadBeaconKey.lean) proves
  `odd`, `influence` and `programmable`.
* [Install](../../../Rule30/WatchHeadBeaconInstall.lean) proves installation
  on fixed backgrounds and `separate` for all later ages.
* [Delay](../../../Rule30/WatchHeadBeaconDelay.lean) and
  [Copy](../../../Rule30/WatchHeadBeaconCopy.lean) prove the binary rule.
  `Stream.step` proves the transition for the streamed wait.
* [Event](../../../Rule30/WatchHeadBeaconEvent.lean) and
  [Trial](../../../Rule30/WatchHeadBeaconTrial.lean) verify unique durations
  and exact marked and empty-tape reports for the restarted observer.
* [Choice](../../../Rule30/WatchHeadBeaconChoice.lean) and
  [Growth](../../../Rule30/WatchHeadBeaconGrowth.lean) prove
  `Choice.every`, `Choice.grows` and `Choice.active`.

The Lean statements quantify over arbitrary lengths. The runnable
demonstration uses the five recorded finite fanout clocks and a
separate replay budget for Q. The physical cost grows rapidly.
Even three active bits exceed the default return search in the
examples checked. The two-bit cases above both use Q=512.
