# Watch a child reread a newly admitted bit

[Read the first arrival again](https://rule30.computer/#circuits?demo=growth&mode=wheel&t=429575) ·
[Invert only that arrival](https://rule30.computer/#circuits?demo=growth&mode=wheel&word=10%2F1&t=429575)

Start [Wheel](../wheel/README.md) at its first eight-cell packet.
The default input is head 1 and waiting bit 0. Two successive
instructions append the head XOR 1 and then the head XOR 0.
One [raw replay](forward_loom_wheel_run.py) follows Rule 30 through
both admissions and a third child read. The second replay uses
the same initial cells and inverts one bit after tick 206739.

~~~sh
make preload_fast orbit_fast
python3 -m research forward_loom_wheel_run 1 0 --masks 10
python3 -m research forward_loom_wheel_run 1 0 --masks 10 --flip 0
python3 -m unittest discover -s tests -p test_forward_loom_wheel_run.py
~~~

| Tick | Physical event | Raw | First admission inverted |
|---:|---|---:|---:|
| 0 | Packet bits at 16860 and 16863 | 10 | 10 |
| 16075 | Child at 1733 | 1 | 1 |
| 206739 | Pin at 16868 before intervention | 1 | 1 |
| 206750 | Packet bits | 00 | 01 |
| 222825 | Child at 1733 | 0 | 0 |
| 384372 | Five samples at site zero complete a match | Yes | No |
| 413489 | Pin at 16868 | 1 | 1 |
| 413500 | Packet bits | 00 | 10 |
| 429575 | Child at 1733 | 0 | 1 |

The first admission replaces the waiting bit. The old waiting
bit becomes head, so the next child sees zero in both runs. On the
following turn the two children at the same address disagree.
The site-zero comparison recognizes packet 00. In this XOR
demonstration it indicates a state visit. It means empty tape
when using the restricted cyclic tag encoding.

## Browser seed format

`board(q, b, masks=(1, 0))` returns a `rule30.Row` on zero
exteriors. Each mask installs one turn. All four input packets
share the same western installation for a given sequence of masks.
The compiler uses the two plate distances 16999 and 1034 and
the fixed final 19-tick receiver. It calculates the initial
western cells from the instruction sequence alone.

`packed_west(masks)` returns the first site and a byte string.
Bit 0 in the first byte is the westernmost cell. For two masks
the first site is −436129 and the strip is 452985 bits in 56624
bytes. Replace padding at bit index 452985 with the packet
`[78, 238, 26, 178][2*q+b]` in increasing bit order, extending
the buffer by one byte. The resulting initial interval ends at
site 16863. Sites outside it are initially zero.

`replay(q, b, masks, flip=None)` gathers all samples on one
uninterrupted evolution. The optional zero-based `flip` inverts
site 16868 immediately after sampling tick
`206739 + 206750*flip`. This is a separate diagnostic orbit.
`windows(n)` yields triples of tick, first site and width. The
last observation is at `206750*n + 16075`. The replay includes
the five detector samples for each complete turn. The
[Lean theorem](../../../Rule30/ForwardLoomBendWheelAlarm.lean) checks
every time offset on a full installation.

This finite replay omits the initial Bend launch and includes
enough of the next western program to cover the last child.
Its zero exterior gives no claim about future turns past that
horizon. It tests repeated admissions into two slots.
