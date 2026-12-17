# Releasing one bit from a bank of recurring records

Each record has two physical forms. Rule 30 exchanges them every **23
ticks**, forever. Changing one record has no effect on any other
record. A single independent enable cell can expose the stored bit
at the far end of the first record and use it in a distant write.

The released bit also selects the starting position of an unbounded
scan. At every scale of that scan a block of physical cells repeatedly
chooses whether to complement the next target. The target can hold
either bit independently of the controller. One read supplies the
opposite bit at the following visit.

Run the [replay](quad_hidden.py) from the repository root.

```sh
make orbit_fast
python3 -m research quad_hidden 1101 --enable 1 --delay 12 --bits 101
python3 -m research quad_hidden 1101 --enable 0 --delay 12 --bits 101
python3 -m research quad_hidden --check
```

The first argument lists the stored bits in increasing site order.
The three payload bits are the first target, the mask and the second
target. All inputs are encoded at tick zero. The replay samples an
ordinary Rule 30 orbit without interventions.

## A record with two time scales

A ray numbered j visits physical site j + t at tick t. Write H for a
tick in these coordinates.

```text
H(x)[j] = x[j] XOR (x[j+1] OR x[j+2])
```

To search for a record, follow two temporal columns A and B at the
boundary of a known region. Only A and Y = A OR B are needed. A new
column X on the left must satisfy X(t+1) = X(t) XOR Y(t). Either
initial bit is allowed. For columns of period 46 the parity of Y
must be even. The new pair is X and X OR A.

Two paths starting at the same pair of period 23 form the record.
A 242-cell path returns to the pair six phases later and has internal
period 46. A 13-cell path returns four phases later and has period
23. The [encoder](quad_hidden.py) checks the two paths, concatenates
seven short paths, one long path and three short paths in spatial
order, and takes the two phases 23 ticks apart. The total shift at
the boundary is 46. This yields two 372-cell words.

Word d has d on ray 328. After 23 ticks it is word 1−d, and after
46 ticks the entire word has returned. The first 48 sites are
identical across both words. In particular the first two rays have
the same trace for both choices. The proof checks all joins, then
applies to every record of an arbitrary bi-infinite array. A finite
input can use word 0 on both sides.

## Enable and distant write

Start the selected word at ray 0. Enable u is a literal bit on ray
372, initially zero in both forms of the next word. Changing it
preserves all higher rays. The other records can have arbitrary
contents and cannot affect the computation on rays at or below 372.

At tick **322** the values are as follows.

| Ray | Value |
| ---: | --- |
| 0 | q = u AND d |
| 1 | 1 |
| 328 | d |
| 372 | u |
| Above 372 | Every original bit |

With a common left continuation, the entire region below ray 0
agrees across all input choices through tick 322. One useful
continuation consists of a fixed 1,541-cell patch and a period-48
left background. Its entire negative half-line becomes blank at
release. The encoder obtains this continuation by choosing each
initial bit to cancel the parity of its first 322 driving bits.
The temporal boundary pair then enters a cycle of length 48.
The proof checks the resulting packed cones directly.

Choose any positive even delay t. Put the first target on ray
j = −2t, the mask on j−1 and the second target on j−2. Only those
three initial sites need preparation to load arbitrary bits b, a, c
at release. This preparation is independent of the whole bank and
enable. Let z = b XOR q.

| Tick | Ray | Result |
| ---: | ---: | --- |
| 322 + t | j | z |
| 322 + t | j−1, j−2 | a, c |
| 323 + t | j | NOT z |
| 323 + t | j−2 | c XOR (a OR z) |
| 324 + t | j−2 | c XOR [a = z] |

The first write therefore controls a second physical write on the
next tick. In the example above, release produces q = 1. The first
target changes from 1 to 0 at tick 334. The second target holds 1
at tick 335 and changes to 0 at tick 336.

Every finite suffix down to ray −w returns after
46 × 2^(373+w) ticks. The reason is triangularity. Once the two
driving rays recur, one more ray needs at most two repetitions to
return. This gives a sufficient interval for repeating both writes
with all inputs restored. The interval can be extremely large.
The native replay checks the first writes. Induction proves the
returns.

## A scan with unbounded addresses

Use the fixed preparation without the three payload changes. At
release the leftmost 1 is at ray 0 if q is 1 and ray 1 otherwise.
Both branches launch a [recurring scan](../../../Rule30/WatchHeadClock.lean)
with period P = 46 × 2^373 on the upper suffix. The original bank,
the enable and the decision are present at every launch. Every
positive launch stops at a unique address determined by the current
bits. Address i is visited every P × 2^i ticks. Its ray R(i) recedes
strictly to the left with no bound.

The probe reads the old bit. The crossing writes its complement.
The next probe at this address reads that same physical result.
Changing just the initial bit at R(i) chooses the other starting
value. Everything below that address can be arbitrary. Each finite
part of the deeper payload is recoverable after a fixed number of
visits. The theorem also gives the distant two-write operation within
the clear interval of each visit.

## A physical decision at every scale

The following argument works for any scan train with a recurring
right suffix and a leftmost 1. Fix i and k. Use intervals of P × 2^i
ticks and a target on R(i+k). The sites strictly above that target
encode a controller with exactly 2^k phases along its return orbit.
Its encoding is the actual block of sites from the scan. One
representative per phase is obtained by letting the seed run.
A new target bit and all deeper cells can be chosen freely.

Let f(s) be the change of the target between phases s and s+1 in
the reference run. Rule 30 acts on an independent target b by

```text
(s, b) → (s+1 mod 2^k, b XOR f(s)).
```

This follows because a difference at the highest differing ray
persists there under H. After 2^k steps the control block returns
exactly and the target is complemented. Thus the XOR of the whole
truth table of f is 1. For every digit of s, some pair of indices
differing in that digit alone has opposite decisions. Otherwise
identical entries could be paired and the XOR would be 0.

At k = 1 the actual probe of address i chooses identity or complement
on the target at address i+1. Its polarity is fixed by the seed and
the address. On the next visit the probe reads the prior crossing
output and chooses the opposite operation. The control encoding
includes the rays between taps. The proof permits arbitrary changes
to the target and deeper payload at initialization. It makes no
assumption that flipping a single control cell would install a
different valid encoding.

For a small independent replay, the one-1 train has P = 1.
The same general theorem applies. With i = 0 its first three tables
are `01`, `0111` and `00111101` in phase order. The replay checks
the whole upper block for every phase and a second run with the
opposite target bit and extra lower data.

**Remaining limitation.** The decision functions arise from a fixed
counter trajectory. No compiler for choosing these functions or
assigning a general new value to an arbitrary record is known.
The enable is an input. The recurring scan supplies an unbounded
counter and conditional operations, with no proof of Turing
universality.

## Lean verification

Import `Rule30.Quad.HiddenIsolation`. Names are relative to
`Rule30.Quad.Hidden`.

| Module | Results |
| --- | --- |
| [HiddenTape](../../../Rule30/Quad/HiddenTape.lean) | `move`, `read`, `sealed`, `finite` |
| [HiddenSwitch](../../../Rule30/Quad/HiddenSwitch.lean) | `High.release`, `protect`, `untouched`, `High.periodic` |
| [HiddenLoad](../../../Rule30/Quad/HiddenLoad.lean) | `tails`, `clear`, `Aligned.load` |
| [HiddenWrite](../../../Rule30/Quad/HiddenWrite.lean) | `outside`, `common`, `program_ok`, `Aligned.cross`, `recurring` |
| [HiddenClock](../../../Rule30/Quad/HiddenClock.lean) | `controls`, `selected`, `dispatch`, `pulse`, `unbounded` |
| [HiddenControl](../../../Rule30/Quad/HiddenControl.lean) | `Control.act`, `Control.step`, `Control.restore`, `Control.odd`, `Control.relay` |
| [HiddenBits](../../../Rule30/Quad/HiddenBits.lean) | `Control.sensitive`, `Control.different`, `Control.physical` |
| [HiddenIsolation](../../../Rule30/Quad/HiddenIsolation.lean) | `isolate`, `independent`, `retained` |
