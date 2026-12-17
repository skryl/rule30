# Write one record, consume it on the next sweep

A literal selector chooses between two independently loaded cells.
Each sweep complements one cell and restores the other exactly.
The next sweep uses the **newly written value** in a physical XOR
while changing the other cell. Both records, the selector and the
accumulator are available for every later sweep, on one Rule 30 orbit.

The 32-tick layout stores the XOR as the new accumulator. A shorter
16-tick layout exposes the same XOR during a sweep. Both layouts
alternate their selector. Neither yet lets a general computation
choose a sequence of addresses in growing memory.

## The 32-tick layout

A ray numbered `j` occupies physical site `j+t` at tick `t`. Read
the selector A on ray −6, the records Y and Z on rays −7 and −8,
and the accumulator W on ray −9. Set rays −4, −3, −2, 5, 7, 8 and 9
to one. Set every other ray above −9 to zero. Every cell below −9
can be chosen independently. Blank exteriors suffice.

On every sweep boundary, all fixed bits return and the four literal
registers obey

```
A′ = NOT A
Y′ = Y XOR A
Z′ = Z XOR NOT A
W′ = W XOR (if A then Z else Y)
```

For example, if A is one the sweep changes Y to its complement and
restores Z. At the following sweep A is zero, so the read uses that
complemented Y and stores its XOR with the incoming accumulator.
Z is now the destination and Y survives. The argument works for
every value of the other record.

| Tick | A | Y | Z | W | Change during the following sweep | Read during that sweep |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 0 | 1 | 0 | 0 | 0 | Y | Z |
| 32 | 0 | 1 | 0 | 0 | Z | Y |
| 64 | 1 | 1 | 1 | 1 | Y | Z |
| 96 | 0 | 0 | 1 | 0 | Z | Y |
| 128 | 1 | 0 | 0 | 0 | Y | Z |

An adjacent fifth bit U at ray −10 also receives a computed result.
Its update is

```
if A then U′ = U XOR (Y AND (Z XOR W))
     else U′ = U XOR (Y OR  (Z XOR W)).
```

With A = 1 and W = 0 initially, the first sweep changes Y and restores
Z. During the next sweep **both** U and W are XORed with the newly
written Y, regardless of the initial value of Z or U.

## The 16-tick layout

Move A to ray −5. Put a one at each of 0, 1 and 2. Keep Y, Z and W in
the same places and make the remaining fixed cells zero. The A, Y
and Z updates are identical. W shows the read during the sweep.

| Selector | Write | Read time after start | W at read |
| --- | --- | ---: | --- |
| 0 | Z | 8 | W XOR Y |
| 1 | Y | 6 | W XOR Z |

At the end of the sweep the stored update is
`W′ = W XOR (A OR (Y = Z))`. In both layouts all four registers
return after four sweeps. The data below them can change. Every finite
width of this payload returns after a sufficient power of two.

## A scan starting from the recovered value

The 32-tick layout works directly with the
[unbounded carry scan](../contact/README.md). Choose either bit b,
initialize `(A,Y,Z,W)=(1,b,1,b)`, and leave the lower rays blank.
Before each positive 128-tick launch the following transitions occur.

| Relative tick | A | Y | Z | W |
| ---: | ---: | ---: | ---: | ---: |
| −64 | 1 | ¬b | 0 | 0 |
| −32 | 0 | b | 0 | 0 |
| 0 | 1 | b | 1 | b |

The first sweep writes b, and the second sweep copies it to W. The
scan starts on ray −9 when W is one and ray −8 when W is zero.
At each level i, launches numbered by positive multiples of 2^i reach
the corresponding address. The addressed distances grow without
bound. A later scan reads the complement physically written at the
previous crossing. This is a recurring fixed choice of origin.
The carry scan still performs increment.

## Verification

Import [WatchHeadChoiceTape](../../../Rule30/WatchHeadChoiceTape.lean). The
namespace is `Rule30.HeadChoice`.

* [WatchHeadChoice](../../../Rule30/WatchHeadChoice.lean) proves the exact
  suffix transition, `Ready.forever`, `Ready.write`, `Ready.consume`
  and `stored` for arbitrary data and every sweep.
* [WatchHeadChoiceRead](../../../Rule30/WatchHeadChoiceRead.lean) checks a
  separate dependency experiment. In `Ready.choose`, changing just
  A exchanges the two write destinations. At the intermediate tick
  `Ready.dependency` changes only one physical record. The next read
  changes if that record was written, and stays the same if it was
  the neighbor. `Ready.independent` permits both replacement values
  simultaneously. The ordinary run requires no intervention.
* [WatchHeadChoiceTape](../../../Rule30/WatchHeadChoiceTape.lean) proves
  `Ready.next`, `third`, `third_copy`, `stage` and `scan`. The
  finite checks use kernel reduction. The repeated behavior follows
  by induction and the earlier carry results.

```sh
python3 -m research watch_head_choice 1000 --period 32 --rounds 4
python3 -m research watch_head_choice 0101 --period 16 --lower 101
python3 -m research watch_head_choice --scan 1 --rounds 2048
python3 -m unittest discover -s tests -p 'test_watch_head_choice.py'
```

The replay compares the recurrences with directly sampled physical
windows. Both scan settings passed 2,048 launches and 4,095 visits each
with the AVX-512 runner. These are finite cross-checks.
