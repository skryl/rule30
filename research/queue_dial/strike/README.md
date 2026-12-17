# A real terminal queue head qualifies the physical parity signal

Every nonempty binary label of length n+1 selects the same cyclic
tag program `(10, 0)`. After **at least n+2 nonempty writes on
either branch**, a single stationary detector eventually sees
**01 at sites 0 and 1** exactly when the queue empties. A missed
heartbeat at site zero gives the same verdict.

The new contact combines two inputs on the actual head ray. On the
terminating branch the last generated singleton supplies a physical
zero at its genuine read. The arriving XOR signal comes from an
independent physical computation on the same row. Rule 30 combines
them in one tick, then a six-tick relay, counting that first tick,
drives the transmitter. **Flipping only the genuine head at the read
suppresses every future report**, even with the physical XOR cascade
unchanged to its east.

The [proof](../../../Rule30/QueueDialStrikeWrites.lean) uses a candidate
date and site shared by every label of a given width. The stationary
detector checks every ordinary tick, starting at initialization.
An unknown halt date is still open. The installer computes a moving
rank position and uses triangular inversion, so a change to one
label bit can change many initial sites.

## Which queue runs

Use the [Frontier parity source](../../queue_veto/front/README.md) and the
[uniform initial epoch](../../queue_veto/uniform/README.md). The initial tape of
length K = 14n+12 is taken from the encoded label. The first pass
writes 2n+4 bits. Every one of its appendants has length at most
two, so the pass uses at least n+2 actual writes. Lean bounds the
end of this pass strictly before the contact test.

Set M = 16n+16, A = 2^M, Q = 2^(K+1) and T = 7A−Q. The clock starts at
age Q and uses one tick per strobe. The initial source state appears
after its encoded age minus Q ticks. The installation does not need
to compute that offset.

| Branch | Actual command M | Head | Continuation |
| --- | --- | --- | --- |
| Even parity | T | 0 | Empty at 10A−Q |
| Odd parity | 13A−Q | 1 in 10 | Repeats forever |

Every valid command has its unique Binary parse and the live moves
have unique durations. The actual rank M+1 cell agrees with the
generated head at **each branch's own** command M.

## A common candidate and an actual rejection

Let r be tap M+1 in the reference [physical XOR train](../../../Rule30/QueueVetoFrontTrain.lean).
A moving coordinate i corresponds to site i+t up to one fixed
translation. The train is staged so that its leading pair reaches r
one tick after T. At T both runs have zero there. This is the real
singleton on an even label. The matching low on an odd label is a
[decoy](../../queue_veto/decoy/README.md), outside the actual source history.

| Time | Moving coordinate | Even label | Odd label |
| --- | --- | --- | --- |
| T | r | 0 | 0 |
| T+1 | r | 0 | 1 |
| T+6 | r−8 | 0 | 1 |

The update at r is the bit at r XOR the OR of its two eastern
neighbors. The latter OR is exactly the physically computed parity.
The [relay](../../../Rule30/QueueDialStrikeGate.lean) places decimal 234,
low bit first, at r−8 through r−1 at T. For **every** upper row,
the moving bit at r−8 six ticks later equals the bit at r after one
tick. The two low drive bits seen from farther west have the same
sequence 2, 1, 2, 1, 2, 1 throughout. This keeps the Canal stock
identical under a diagnostic edit at r.

Put L = T+7. The decision is at physical site 41L+33,
and the transmitter receives its answer at 41L+31. On an even
label the first fixed report comes at T+6+72+129L, strictly after
source exhaustion. On odd labels the detector remains silent.
Changing just the decision cell at T in a separate experiment
rejects all parses with a low head and reverses the report in
either direction.

## Preparation and remaining gap

The layout uses the literal label bits and n. It finds r by a
bounded dyadic rank search on the reference train, using a power
of two specified by n. This is a real computation over a potentially
enormous physical strip. It does not call the source simulator,
compute its input age, or branch on a halt verdict. The train
starts at T−(9n+10)−(ceil(−r/2)−1). The gate and receiver are
fitted below the rank. The initial row has a period-533 Canal
exterior west and a blank exterior east.

This contact addresses one anticipated singleton. The independently
computed parity is still needed to reject the decoy. The construction
does not discover an arbitrary future halt, handle a general cyclic
tag program or provide literal local input edits at initialization.

## Verification

```sh
lake build Rule30.QueueDialStrikeWrites
python3 -m unittest discover -s tests -p test_queue_dial_strike.py
python3 -m research queue_dial_strike
g++ -std=c++17 -O3 -march=native native/queue_veto_front.cpp -o /tmp/queue-veto-front
python3 -m research queue_dial_strike --full /tmp/queue-veto-front
```

The replay checks all 32 possible five-bit suffixes of the relay.
For one-bit labels the full rank search gives −22 and −28. Both
decisions are at tick 450,560. The optional native check exhausts
the relevant 128-site moving strips for all two-bit labels as well.
The physical replay starts at the read, uses a shortened two-link
return, and checks the ordinary and edited rows. The complete
installation, elapsed times and infinite silence are Lean results.
