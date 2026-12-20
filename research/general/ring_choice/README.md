# Broadcasting a finite word from a translated single cell

For each positive length k, fix a schedule of k increasing dates and a
set of equally spaced right-moving rays. **Every k-bit message** can
be read, one raw bit per date, on each ray. The only input change is
where a single initial high sits on an otherwise blank line. For any
number of copies the result holds at all sufficiently late observation
epochs. The same seed keeps working.

[Independent writes and holds](STORE.md) add a separate guard to each write.

This gives repeated copies of **one** word. The copies cannot be set
independently by this construction. A translation selects a phase of a
single common orbit. No new controller, general program execution or
halt test follows from this alone.

## A four-tick example

Start with the high at site zero. Put T = 2^d − 113. Each of the four
ways of reading below gives all 16 four-bit words within one 48-site
period. The sites differ between words. Every period farther west
repeats the same arrangement within the certified window.

| Reading | Tick for bit j | Site for bit j |
| --- | --- | --- |
| Horizontal | T | X − j |
| Right-moving | T + j | X + j |
| Vertical | T + j | X |
| Left-moving | T + j | X − j |

Here j runs from 0 through 3. For copy r starting at zero take
d ≥ 550 + 48r and X = T − 496 − 48r − offset. The
[Lean certificate](../../../Rule30/RingChoiceNibble.lean) gives each
offset in `pos`, reading the most significant bit first. For example,
the vertical word 0000 occurs at offset 9 and 1111 at offset 3.
The vertical read stays at one site for four consecutive ticks.
The site depends on the epoch. This says nothing about a fixed center
column over infinite time.

## How arbitrary lengths work

Use the [inverse scan](../ring_scan/README.md) of an isolated high.
In the right-moving frame, a prefix of length d comes back after
2^d ordinary steps. Thus an inverse scan depth L can be observed at
ordinary forward time 2^d − L on every ray of index below d.
The eventual spatial period starts at three after two scans, then
doubles infinitely often. Select the first D = 12k doublings.

1. At the j-th doubling, separation by the old period 3 × 2^j forces
   a disagreement on at least one of two neighboring rays of the new
   word. Both rays cannot agree, because that would synchronize two
   distinct carry states.
2. Use each translation 3u for 0 ≤ u < 2^D. Distinct translations
   differ by an odd multiple of some 3 × 2^j with j < D.
   At that doubling their two-ray signatures differ. This gives
   2^D distinct binary signatures with 2D sampled bits.
3. A [counting argument](../../../Rule30/RingChoiceCount.lean)
   extracts 2k coordinates admitting every assignment. If no m
   coordinates are freely assignable among n positions, the family
   has size at most (5/4)^n × 4^m. Split at the first bit. The union
   of the two suffix families still excludes m free coordinates.
   The intersection excludes m − 1. This gives the bound by induction.
4. [At least k](../../../Rule30/RingChoiceLane.lean) of those
   coordinates lie on one ray. The [phase proof](../../../Rule30/RingChoicePhase.lean)
   chooses a common set of depths, independent of the message. Reverse
   their order to read the bits in increasing physical time.
5. The spatial periods all divide 3 × 2^D. The
   [broadcast theorem](../../../Rule30/RingChoiceBroadcast.lean)
   gives the same dates on all copies. It also gives an explicit
   sufficient width as a function of the chosen ray, the last doubling
   and the desired number of copies.

The bound is intentionally loose. The theorem proves existence and
does not promise an efficient encoder. A finite search can use other
depths when those give smaller schedules.

## Check the observations

```sh
lake build Rule30.RingChoiceNibble
python3 -m research ring_choice 0101 --copies 8
python3 -m research ring_choice 10110 --depth 66
python3 -m unittest tests.python.general.test_ring_choice
```

The [small search](ring_choice.py) intersects packed bit masks for
all translations at once. It determines a common schedule before
selecting the message. The [tests](../../../tests/python/general/test_ring_choice.py)
verify all 32 choices at five bits, check every four-tick orientation
and compare the two-bit example to a literal forward cone.
