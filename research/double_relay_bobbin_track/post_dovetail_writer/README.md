# A shared tape generator and the information in one appointment

[The Dovetail service](../post_dovetail/README.md)
can generate its shared west with a fixed numerical transition. It
still needs an unbounded initial tape. A separate calculation shows
why synchronizing jobs with this particular calendar is difficult.

## One register for the western supply

Let H be the protected horizon and put w = 923 + H. Starting at
site 37 and reading west, pack w literal bits into the low field of
an integer z. Bit w−1 is the new high marker. Store the stage n in the
next w bits and put one high at bit 2w. Initially z = 2¹⁸⁴⁶ + 2⁹²².

The top bit gives w. From z alone and the fixed service it is possible
to recover n, install any eastern header, produce the scheduled
appointment and advance to the next z. Every low field is a prefix of
the next low field. To recover western site 37−i it suffices to use
`i.log2+1` transitions with Lean's convention `0.log2=0`.
This bound counts transitions only. Neither their cost nor the
register size is logarithmic. The service includes the enumeration
of jobs and the rank schedule.

## How much the date reveals

For command i and eastern period P let S = P·2^(3i+1). Write g for
the distance of its moving tap west of 38. If T is the launch tick,
k the number of hops and R the site-164 receipt tick, then

```
T = S·q
q = body(current queue)/2 + 2 + charge + 70g
g + 126 + k = T
R = T + 64360k
```

The charge is 70 or 105. The finite-stage marker gives g ≤ 3S.
The following calculation needs only S and the **assigned** date R.

1. Set b = floor((R+64360·126)/(64361S)). Then 0 ≤ q−b ≤ 3.
2. For d = 0, 1, 2, 3 compare S·d to R−S·b modulo 8045.
   If P is not divisible by 8045 these four residues are distinct.
   The matching d is q−b, since 64360 = 8·8045.
3. Recover T, k and g from the equations. The low octal digit of
   q−70g identifies the charge. The remaining octal digits of
   body/2 are 2 and 3, encoding low and high from the front of the queue.

Thus equal scales and receipt dates force identical queues, even
across different western preparations. The argument extends the
[power-of-two inverse](../../../Rule30/DoubleRelayBobbinTrackPostReaderReceipt.lean)
to periods including multiples of five. The divisibility restriction
belongs to this inversion method.

Even at different scales, if two dyadic appointments share a launch
time and site, the strict past of their moving first pins already
reveals both heads at 35 equally spaced earlier dates. Opposite heads
require differing histories on that pin. This does not imply different
initial western tapes. A raw receiver still depends on the physical
input at launch. The date calculation supplies no physical trigger.

## Checks

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail`.
`Writer.runState`, `report`, `append`, `install` and `generated` prove the
transition and tape properties. `Collision.synchronized`, `echoes`,
`recover` and `receipt` prove the timing statements.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostDovetailReceipt
python3 -m research double_relay_bobbin_track_post_dovetail_writer
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_post_dovetail_writer.py'
```

The tests use synthetic packed prefixes, arithmetic checks on all
nonempty words up to length five, and four actual moving commands on
each of the inputs 01 and 11. For example at scale 512, hypothetical
receipts 49353945776 and 99343520640 recover the respective live
queues 01 and 1001. The tests evolve the finite periodic tap bands
directly and check their 35 earlier readings. They do not expand
the long courier flights or the entire calendar.
