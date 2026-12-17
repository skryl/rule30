# Two distant bits collide and choose a recurring alarm's first date

Two independently editable bits travel in opposite directions for
an arbitrarily long distance. Their collision produces XOR and, one
tick later, AND. The AND chooses which westbound signal reaches a
fixed [Glint detector](../post_glint/README.md)
first. Changing only the generated AND interchanges the dates on
every input. The ordinary computation needs no intervention.

The receiver tests five stationary sites on every tick. Both output
lanes cause recurring reports. The first date carries the Boolean
answer. Eventual reporting alone cannot separate the four inputs.

## Coordinates and exact dates

Choose any even T ≥ 4. Place the collision at any positive multiple
p of 28 satisfying p > 21T+9. One choice is p = 28(T+1).
Only two cells of the initial row depend on the operands.

| Tick | Physical sites | Contents |
| --- | --- | --- |
| 0 | p+T and p−T+2 | a and b |
| t from 0 through T−2 | p+T−t and p−T+2+t | a and b |
| T−1 | p−1, p, p+1 | 1, NOT b, a XOR b |
| T | p | a AND b |

At tick T all sites strictly west of p match the unperturbed
28-cell carrier. At the next eight sites starting at p, the raw
little-endian integers for 00, 01, 10 and 11 are 2, 6, 16 and 23.

| Generated AND | First alarm d | First alarm if the AND is flipped |
| --- | --- | --- |
| 0 | T+p−9 | T+p−2 |
| 1 | T+p−2 | T+p−9 |

After any restart r ≥ d, another report occurs in the closed
interval from r through 2r−d+27. This applies with the appropriate
first date on both the ordinary and diagnostic runs.

For example, T = 8 and p = 252 place a at 260 and b at 246. The
ordinary receiver first reports at 251 on 00, 01, 10 and at 258 on
11. Flipping only the bit at site 252 on tick 8 reverses those
choices. The same receiver and western preparation serve all four
runs.

## Building the row without the two operands

Let q = p−T. From q eastward the initial data are the little-endian
bits of

```text
2 + 4b + a · 2^(2T).
```

In a frame moving east one site per tick, the update on a packed
right half-row is H(x) = x XOR ((x >> 1) OR (x >> 2)). The two
values 2 and 6 alternate with 3 and 5 respectively. As in
[Probe](../../forward_loom/probe/README.md), their first bit and the OR of
their first two bits agree. The high operand travels west through
the intervening zeros. The OR and first bit stay common even on
the tick of the XOR.

These two boundary readings suffice to reconstruct the western
cells independently of a and b. Start with the periodic carrier
strictly west of p at tick T. To undo a tick, let y be the later
row and let j be the moving boundary site at the earlier tick t.
The first bit at j is t modulo two. The OR at j and j+1 is one.
Use the inverse rule successively to the west.

```text
x(i) = y(i+1) XOR (x(i+1) OR x(i+2))
```

Twenty-one consecutive carrier values in y determine the earlier
carrier value regardless of the two eastern bits. Thus the initial
western exterior strictly below p−21T repeats the same carrier with
phase shift 6T. The complete installation needs only a finite patch,
a fixed period-28 west and an all-zero east. The detector is quiet
through tick T.

This construction transports both input bits and uses their
generated cell in a later physical signal. In
[Rally](../../track_chime/rally/README.md) each input contact is already in
place at tick zero. Here the bits start 2T−2 sites apart. One
meeting is specified by the installation. The open tasks include
launch from an unscheduled computation and a signal family in which
one arithmetic outcome remains quiet forever.

## Verify

```sh
lake build Rule30.DoubleRelayBobbinTrackPostGlintMeetResult
python3 -m research double_relay_bobbin_track_post_glint_meet 8
python3 -m research double_relay_bobbin_track_post_glint_meet 8 --flip
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_glint_meet.py
```

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet`.

- [separate, symbol, collision](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeet.lean)
  supply packed propagation and exact output bytes.
- [west, meetEast, live](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetBoard.lean)
  certify the common preparation and the physical AND.
- [literal, flights, crossing](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetFlight.lean)
  locate the inputs, their opposite flights and the first XOR.
- [initial, start](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetWest.lean)
  prove the periodic west and exclude startup reports.
- [contact](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetLaunch.lean)
  releases either lane even if the eastern suffix after the eight
  arrival bits is changed at the meeting.
- [diagnose, nand, family, permanent](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetResult.lean)
  give the two first dates, intervention, unrestricted flight lengths
  and repeated reports.
