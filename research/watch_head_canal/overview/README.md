# A generated Queue write reaches a stationary pair at arbitrary distance

Watch **01 at absolute sites 0 and 1** on every ordinary Rule 30
tick. The cyclic appendants are 1 and 0. Phase 1 is marked when it
reads a one. On tape 1 the unmarked first command writes a one and
the next command is marked. The sender can sit arbitrarily far from
the detector.

For any nonnegative n, put the sender station at b = 41n. The same
67-cell patch and period-533 western exterior work at every distance.
Only the placement changes with n. There is no time limit, inverse
preparation of a command sequence or moving measurement in the alarm.

| Initial tape | Event at the sender | First 01 at sites 0 and 1 |
| --- | --- | --- |
| Empty | Locked at 260 | Never |
| 0 | Locked at 273 | Never |
| 1 | Packet at 1,142 | 1,142 + 129n |
| 1 with a single diagnostic edit | Locked at 1,144 | Never |

The unmodified one branch has a real generated data change at tick
196 and site b+248. This is the highest differing tap between a
written one and zero. Its physical value on the one branch is low.
The last row of the table comes from a separate comparison, setting
this single cell high on that tick. It suppresses all future reports,
at every station, for every separation.

For example, at n = 3 the generated write is at site 371. The packet
appears at site 123 on tick 1,142. It reaches 82 on tick 1,271,
41 on tick 1,400 and the stationary detector on tick 1,529. Each
arrival is the first 01 at that pair. Rule 30 itself performs every
transfer.

## Why the transmission continues

On the undisturbed medium, the time columns at relative sites 0 and 1
are 0x13D6 and 0x1290, with the low bit first. To go one site west,
replace the pair a,b with `(rotateRight(a,1) XOR (a OR b), a)`,
rotating in 13 bits. The original pair returns after 533 replacements.
The columns 41 sites farther west lead by exactly one tick. Until the
pair 01 appears at a station, its entire western half retains the
specified columns.

A packet consists of this western half at phase 11 and the word
**0x0ADB on the following sixteen sites**, lowest site first. Every
higher site is free. At a station 41 sites farther west, the intervening
41 cells now read 0xB43A3761B3. For the next 129 steps, the
[prefix table](../../../Rule30/WatchHeadCanalTable.lean) keeps a common low
prefix and a set of six-bit endings. The kernel checks both possible
fresh eastern bits at each step. No earlier 01 occurs there, and the
identical sixteen-site packet is present on arrival. Induction proves
this for all distances. In particular, each incoming packet can
tolerate an arbitrary replacement of all data beyond its sixteenth
site without affecting the first arrivals farther west.

An independent [silent set](../../../Rule30/WatchHeadCanalSafe.lean) admits
forty eleven-bit prefixes at phase zero. Each returns to this set
after thirteen ticks without a hit, for any higher continuation.
Thus silence after a lock is permanent, even though the upper field
continues evolving.

The same medium gives a one-cell switch. With the following eighteen
sites set to 0x2A954, the first 01 is at 11 + 129n. With 0x2A95C it
never occurs. These layouts differ only at site b+4, and the result
is independent of the entire suffix from b+19 on.

## The actual Queue

The patch begins at b+1. Sites b+1 through b+51 contain
0x2F7200151329C. At b+52 place the four-tick Queue word
`walk(55 << 10, 1 + 4 × launch(0, w))`. The rest is zero. The
[Queue proof](../../../Rule30/WatchHeadCanalQueue.lean) uses a moving reader
to verify the real command and generated symbol. This passive reader
does not change the orbit or decide when the stationary alarm is read.

The exact source result covers the empty tape and both one-letter
tapes. Separation, packet count and the time to the first detector
hit are unbounded. The first source mark here is always at step 1
when it occurs. Extending the causal test to a first mark after
arbitrary unmarked commands remains open.

## Verification

Import [WatchHeadCanalKey](../../../Rule30/WatchHeadCanalKey.lean). In
`Sentry.Canal`, see `Pulse.transfer`, `Pulse.arrival`, `Locked.forever`,
`generated`, `first`, `exact`, `send`, `openKey` and `closedKey`.

```sh
python -m research watch_head_canal 3 --diagnostic
python -m unittest discover -s tests -p test_watch_head_canal.py
```

The replay verifies the finite cones and regenerates the prefix
certificate. The tests also check the first 01 at every relay on
a six-station path, and check the single-cell switch on different
periodic upper suffixes. The proofs of unbounded transmission and
permanent silence are in Lean.
