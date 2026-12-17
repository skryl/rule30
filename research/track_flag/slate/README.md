# One raw cell with the Queue checks in the reader

For a listener joining a running orbit, use [Fresh](../fresh/README.md). It starts at any ordinary tick and fits in 74 or 63 mutable bits with the packed checker. The original Solo and Pocket listeners require packet alignment at startup.

[**Solo.cm2 and Solo.twinCM**](../../../Rule30/TrackFlagSoloResult.lean) prove a halt criterion for both full eight-phase two-counter compilers. For every source program, initial counter state and cutoff C,

\[
  \exists t>C,\;\text{reader reports at }t
  \quad\Longleftrightarrow\quad
  \text{the source machine terminates}.
\]

The reader gets **one raw cell every ordinary tick**. The row is the original, unedited Rule 30 orbit of the compiled finite patch on two blank tails. With a fixed interpreter, every program and every input uses the same path and the same finite control.

| Component | Inputs | Verified property |
|---|---|---|
| [Address](../../../Rule30/TrackFlagSoloClock.lean) | Ordinary tick t and the fixed exponent b of the strobe period | Zero or one step right per tick. The moving offset x(t)−t never increases and tends to minus infinity. |
| [Sensor](../../../Rule30/TrackFlagSoloReader.lean) | One raw bit, no address or timing signal | Finds a physical marker, then passes the bit three ticks later to the verifier. |
| [Verifier](../../../Rule30/TrackFlagRegistersBuffer.lean) | A serial stream of bits | Checks successive Queue rows with a fixed table, two rule indices, one offset, a validity bit and a packet buffer. |

[Solo.bound](../../../Rule30/TrackFlagSoloBound.lean) gives an injective packing of the complete reader state into **92 bits** for the first interpreter and **81 bits** for the twin. This includes the marker detector and the delay. The fixed read-only appendant tables and the external address computation are excluded. These tables are very large. The [two-neighbor version](../../../Rule30/TrackFlagRegistersDuo.lean) uses 88 and 77 bits respectively.

This is a moving external observation result. The path is highly scheduled and stays near the eastern edge. Its clock serializes all candidate rectangles. The finite receiver checks local transitions, while the orbit controls which first rows match. This leaves a fixed physical halt detector open.

## The clock never evaluates a rule

Let \(P=2^b\). The [shift implementation](../../../Rule30/TrackFlagShiftPacket.lean) uses binary logarithms, shifts, masks, additions, comparisons, truncated subtraction and small constant multiples. It has no loop over the candidate, no appendant data and no variable multiplication or division. The word-operation convention includes finding the leading set bit of a clock-sized word. Define \(L(x)=\lfloor\log_2 x\rfloor\) with \(L(0)=0\).

1. Set \(e=\max(0,\lfloor L(t\mathbin{\gg} b)/16\rfloor-1)\). An epoch is enabled if \(L(e)\ge 2b+16\).
2. Set \(d=\lfloor L(\lfloor L(e)/16\rfloor)/2\rfloor\), \(n=2^d\), \(W=16n^2\). The low \(4+2d\) bits of e select a bit position in a block of W epochs. The next \(3n^2\) bits are an arbitrary octal square X. Enabled epochs have \(16n^2\le L(e)\), by [Slate.allowance](../../../Rule30/TrackFlagSlateScale.lean).
3. The first row is the low \(3n\) bits y of X. The trial date is \(T=P(3\cdot2^{16(e+1)}-1-y)\). Disabled epochs use \(T=3P\cdot2^{16(e+1)}\).
4. The [fixed alignment](../../../Rule30/TrackFlagSoloSchedule.lean) gives \(m=6(e+1)+2\), \(F=T+m\). Start on moving offset \(-2-2m\). In an enabled epoch pause at T−3 and from F+2 onward, skipping F+6 when the raw packet bit is zero. Stop after twelve pauses in total. A disabled epoch has only twelve consecutive departure pauses from F+2.

Every other tick advances one absolute site to the right. Every epoch consumes exactly twelve rays. [Solo.bounded](../../../Rule30/TrackFlagSoloClock.lean) bounds x(t)−t between \(-30-\lfloor3L(t)/4\rfloor\) and \(-18\). All of this is a function of t and b alone.

## Why the orbit delivers a complete rectangle

The original input tape w is encoded by \(B([])=0\) and \(B(c::w)=4+2c+8B(w)\). At T the underlying Queue phase is \(3\cdot 2^{16(e+1)}+B(w)-y\). A long enough blank band forces this phase to be divisible by \(8^{n+1}\). As y occupies only n octal digits, the extra zero digit rules out longer inputs with the same low digits. [Feed.raw and Feed.recognized](../../../Rule30/TrackFlagSlateMatch.lean) prove equality \(y=B(w)\) even for an arbitrary, potentially malformed query.

The [one-ray marker](../../../Rule30/TrackPairReadSingleKey.lean) 00100 requires a pause. Two such markers with the required quiet interval necessitate the blank band. On a match, the entire relevant suffix at T−1 is the literal header.

Both universal tables have the same first seven seed bits, **1010010**. Reverse two Rule 30 steps from this prefix and its three western zeroes. All sixteen assignments to the four unknown eastern boundary bits force the same one at T−3 on ray −3. [Solo.fixed](../../../Rule30/TrackFlagSoloHeader.lean) proves this, then [Solo.aligned](../../../Rule30/TrackFlagSoloAlign.lean) carries that one west in steps of three. The opening ray −2−2m equals −18−12e, always a multiple of three. This fixes the alignment for every epoch of both interpreters. [Solo.detected](../../../Rule30/TrackFlagSoloHeader.lean) proves the marker report occurs exactly when the query matches the input on an enabled epoch.

The [first row is constant](../../../Rule30/TrackFlagSlateBlocks.lean) across a whole block. Every bit gets through or the whole rectangle is absent. Padding a terminating run to larger square sizes yields arbitrarily late accepted blocks by [Slate.late](../../../Rule30/TrackFlagSlateLate.lean).

At F+3 the closing marker completes. At F+6 the path either pauses or advances. The western edge at this odd age has a one at index six and a zero at index seven, numbering from zero. [Solo.payload](../../../Rule30/TrackFlagSoloPayload.lean) proves the observed cell equals the chosen bit of the rectangle. There is no separate wire carrying the bit or telling the reader when to listen.

## What the receiver checks

Each 16-bit packet is serialized most significant bit first. In row order and then column order, the clock reads raw fields at the indicated positions. A missing row or column is filled with zero.

| Packet bits | Data for row r, column c |
|---|---|
| 0–2 | Head digit of row r |
| 3–5 | Digit c+1 of row r |
| 6–8 | Digit c of row r+1 |
| 9 | First packet of this row |
| 10 | First packet of this square |
| 11 | Last packet of this square |
| 12–15 | Zero |

The [finite checker](../../../Rule30/TrackFlagRegistersCore.lean) selects one fixed appendant from the old phase and head digit. It checks the tail first, then the appendant, then zero padding. A pending appendant at row end is a failure. The last transition must reach the empty tape. The next block starts fresh. Because the first row is the genuine tape, the row checks force every later row to encode the actual successor.

[Slate.sound](../../../Rule30/TrackFlagSlateRows.lean) proves that every accepted square halts. [Slate.squares](../../../Rule30/TrackFlagSlateWitness.lean) proves that every terminating run fits in all sufficiently large squares by repeating the empty row. [Solo.atTick](../../../Rule30/TrackFlagSoloTiming.lean) accounts for every ordinary tick of the physical stream. A possible report in a delivered block occurs exactly at F+6 of its final epoch.

## Checks

```sh
lake build Rule30.TrackFlagSoloResult
python -m unittest discover -s tests -p test_track_flag_slate.py -v
```

[track_flag_slate.py](track_flag_slate.py) contains the executable schedules and controls. The nine tests cover the sixteen possible header boundaries, raw packet fields, all possible second rows for several two-row systems, absolute and relative motion, initial ordinary samples and complete matched blocks of 64 and 256 bits. The [replay fixture](track_flag_slate_replay.py) reconstructs local openings by reversing the literal header, skips the proved blank interval and evolves the exact eight western edge cells. It retains packet state across windows. These checks use small cyclic tag examples and omit the long coasts. The all-tick universal statement is proved in Lean.
