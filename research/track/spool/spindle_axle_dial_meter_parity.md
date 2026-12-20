# The delayed count drives a conditional decrement

The receiver uses the timing of one physical pulse twice. The [signed
tape](spindle_axle_dial_meter_fold.md) emits q2 at a data-dependent
time. A 32-ray register cycles through the low two bits of the elapsed
count while waiting. On contact it receives the enable bit from the
pulse, emits a trit encoding parity and decrements the pair modulo four
if enabled. The control, old pair, borrow and result are ordinary cells
on a single Rule 30 orbit. A change to one stored bit affects every
later read through contact.

## Replay

From the repository root, with the orbit runner built, try

```sh
python -m research.track.spool.spindle_axle_dial_meter_parity 00100 1 c0+ c0+ --close
python -m research.track.spool.spindle_axle_dial_meter_parity 00100 1 c0+ c0+ --close --flip high
python -m research.track.spool.spindle_axle_dial_meter_parity 00100 1 c0+ c0+ --close --flip borrow --visit 2
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_parity
```

Here the selected source bit is 1. Each c0+ keeps that bit and adds
it to the count. The optional closing record 00. forces the final bit
to zero without changing the sum. The first run produces

| Visit | Tick | Normalized | Packet | Stored | Enable | Borrow | Result |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 676410 | 5210 | 1210 | 0 | 0 | 0 | 0 |
| 1 | 682554 | 5210 | 0710 | 1 | 0 | 0 | 1 |
| 2 | 688698 | 8710 | 9210 | 2 | 1 | 1 | 1 |

The second run changes only the high result cell just after its first
sample. The next two stored values are 3 and 0. The release still occurs
at visit 2 and computes 0−1 mod 4 = 3. In the third run the input pair
remains 2, but a one-cell intervention on the borrow suppresses the
high-bit toggle, giving 3.

## Addresses

The scale factor M is 64. Let T be the nominal arrival time from tape
length, c the signed sum and b the final controller bit. The construction
requires c ≥ 0, allowing negative intermediate sums. The q2 pulse arrives
at T + 6144c + 12b. The apparatus is initialized using T alone. At
T + 102 the 32 western register cells hold 0x186addf, least significant
bit first, immediately west of the 120-ray normalizer. The idle pair
at their eastern edge repeats every 96 ticks. Under this drive the
first 31 rays next to the normalizer return after 128 such epochs,
and adding the remaining western ray doubles the period.

At visit k ≤ c sample R = T + 6144k + 102. The replay places the
receiver's western edge at ray zero. Ray i means site i+t at tick t.
Each entry in the table is relative to R.

| Tick | Ray | Value |
|---:|---:|---|
| 0 | 47 | Contact, k = c |
| 0 | 40 | Enable a = (k = c and b = 0) |
| 16 | 0 | Stored high bit h = floor(k/2) mod 2 |
| 16 | 1–16 | q0 for even, q1 for odd, with bit 15 set only when enabled |
| 16 | 9, 13, 16 | Parity p, its complement, and a |
| 18 | 12 | p AND a |
| 23 | 7 | p XOR a |
| 24 | 4 | Borrow = a AND NOT p |
| 27 | 0 | h XOR borrow |

The last two result bits encode (k−a) mod 4. With a closing 00. record
there is always an enabled visit and the enabled trit is a complete
q0 or q1. The replay reads all visits through the first contact marker.
There is no external decision or edit between the instructions in the
unedited run.

## Checked results and limits

All Lean module names below start with
`Rule30.TrackSpoolSpindleAxleDialMeterFoldParity`.

- `Run` and `Gate` produce the packet and prove that flipping either
  of its gate inputs changes the conjunction as prescribed.
- `BorrowRun` and `BorrowGate` establish the two-bit computation at
  every visit through contact. A single edit of the normalized enable
  cell reverses the decision. A single edit of the active borrow flips
  the updated high bit.
- `BorrowReuse` proves that flipping the high result cell at any earlier
  visit flips both high reads at **every** later visit through contact.
  The packet and the release remain unchanged.
- `BorrowBoard`, `BorrowProgram` and `BorrowFixed` connect this circuit
  to the actual next-letter bit of the eight-phase construction.
  `Fixed.active` supplies the closing operation for every signed tape
  safe on both incoming bits. The small replay above uses the miniature
  source to keep run time manageable.

The computation concerns two low bits of an unbounded nonnegative
count. Between visits the register is advancing through time. No proof
yet sends the terminal result into a fresh signed-tape execution or
preserves the full remaining count for arbitrary further updates.
These are scheduled moving-ray observations. A stationary alarm and a
self-sustaining simulation of the universal source remain separate goals.
