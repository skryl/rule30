# Funnel

The **first 11 anywhere on a cyclic tape** can reach the stationary
[Sound oscillator](../../compass_bell_seven_sound/port/README.md) after arbitrarily
many commands of one uninterrupted [raw Queue](../../compass_queue/overview/README.md).
A generated one performs the write. Changing just the second data tap
on the append tick prevents both the complete packet parse and every
future clock failure.

This is a marked write. The positive source continues growing. The
negative source drains and leaves the oscillator running forever.
The input family and command at which a write can first occur are
restricted. The installation prepares for that possibility.

## Source and detector

Number phases from zero. Use the cyclic rules **ε, 1, 11, 11** and
literal tape

    a₀000 a₁000 … aₘ₋₁000 0v

where m is arbitrary, every a and v is a free bit, and L = 4m+2.
The first L−1 commands write nothing. Even a high a is in phase zero.
No two ones are adjacent anywhere on the initial tape or on any
successor through command L.

* If v is low, command L consumes the last symbol. The tape stays empty.
* If v is high, command L appends 1. Command L+1 consumes that new 1
  in phase two, appends 11 and enters phase three. Exactly 4k further
  commands bring it to phase three with k+2 ones.

Here command one starts on the initial tape. All commands and all
intermediate ticks use a single ordinary Rule 30 orbit. The Queue
period is 208, the physical header reads 11111 with shape 0,1,2,2,
and every launch occurs at phase zero of the 13-tick oscillator.
At each launch through the append, the clock face reads 1110 at sites −3 through 0.

To detect the write watch **0010 at −3 through 0 on every tick**.
Equivalently, watch just site 0 for three consecutive lows. They
first appear on the same tick, the first disagreement at site 0
with its value 13 ticks before. That last bit should have been high.

The external check `route` only follows raw moves from the initial
row. Its first packet parse on such a route is the positive append.
The negative trajectory also has a later full 11 parse at the
correct address, after its route has ended. This off-route appearance
does not trigger the physical alarm.

## Which bit reaches the clock?

Write E(w) for the initial launch age of w. With j = 12m+4, define

    A = 55·2^(3(L+1))
    H = A − E(0^(L−1) 1)
    K = Σ 2·aᵢ·4096ⁱ
    T = 208 H
    t = T − 208 K
    b = 41(T+7)

At tick t the successful run has its complete parse of 11 at Queue
address 3(L+1). Its second data tap, index 3(L+1)+4 = j+9, is
**absolute site b+33**. All 2^m choices of the a bits yield distinct
contact dates and distinct alarm dates at the same physical site.
The hardware and the latency from append to alarm are common at
this length.

At that tick the 533-site Canal medium extends through b in phase
six. Sites b+1 through b+32 contain 0x7b1115bc, least significant
bit first. With **every cell above b+33 arbitrary**, the next bit
chooses between two outcomes.

| Site b+33 | Rule 30 evolution |
| --- | --- |
| 0 | Permanent lock after 35 ticks |
| 1 | 0xadb at b+1 through b+16 after 57 ticks, with first 01 at b,b+1 |

The latter packet travels 41 sites west in each 129 ticks. Site 0
first misses its high at **t + 58 + 129(T+7)**. The same latency pairs
each earlier Queue launch with a returning trial at the oscillator.
On every one of those trials a diagnostic flip at site 4 breaks the
clock eight ticks later. This common timing does not establish a
causal signal from the earlier launches to their respective trials.

On a separate copy of the positive trajectory, flip the second data
tap at t. This invalidates every complete parse beginning with 11,
including other proposed addresses and arbitrary longer tapes. The
clock now maintains its original rhythm forever. The clock also
remains regular after *any* replacement of the region from b+33
eastward that makes b+33 low. This is a one-bit physical input.
The full 11 belongs to the Queue encoding. The receiver does not
check two arbitrary data bits for equality to 11.

## What the installer knows

The input to `code.row` is v followed by the m free bits. The
exteriors are a fixed periodic wall to the west and blank space
to the east. The installer prepares a candidate horizon T and
a carrier phase from the length. On a bare reference carrier,
the j+9 tap reverses every 512 samples spaced by 2^j strobes.
The installer uses the first rising edge among 1024 such pairs,
starting at age A−2^j. This calibration uses no source trajectory.

Add the literal initial launch rank for the all-low prefix and last
digit v. Fit the receiver below the tap by inverse evolution up to T.
Neither the endpoint tap nor any higher bit is written by this fit.
Advance that row by 208 K ordinary ticks to obtain the initial
installation. In particular, the two v values can have different
western preparation, and the variable contact dates include an
input-dependent advance. The theorem still requires a prepared
comparison horizon derived from L. It does not provide a receiver
for an unforeseen terminal launch.

For m=0 the contact is at tick 5,846,256 and site 239,696,816.
The first broken tick is 760,014,241. Run
`python -m research forward_loom_funnel --carrier` to check the reference tap,
the unrestricted gate, packet relay and dates. This narrow replay
avoids materializing the large input patch. Run
`lake build Rule30.ForwardLoomFunnelResult` for the proof, including
the entire installed row, terminal intervention and all-time
negative result. See `intrinsic`, `physical`, `command`, `echo`,
`separateFailure`, `returning` and `veto` in `Rule30.ForwardLoom.Funnel`.
