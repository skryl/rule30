# A signed zero test controls subsequent operations

The [signed counter](MAJORITY_SIGNED.md) ends with a computed
value `N`. Two continuations use its actual comparison bit. One
hands the bit to a serial arithmetic program and then to a fixed
all-time detector. The other selects a 24-tick clock acting on an
arbitrary finite memory. Both run without editing Rule 30.

The constructions accept every legal signed program. As before,
subtracting one at zero is excluded. Every command has one raw
operand cell at time zero. The length `m` fixes the contact time
`T = 33 + 168m`. Set `i = floor(N/2)`. In both layouts the useful
slots have indices `0 ≤ j ≤ i`. Define

```text
b = [2j < N]       h = j mod 2       k = floor(j/2) mod 2.
```

A [moving operand scan](MAJORITY_WORD.md) extends the first track.
A failed transition at any digit can reach the fixed detector, with
the first mismatch tracked back to a specific initial site.

## A zero-sensitive program and alarm

For the first layout let `p` be the west site of the contact.
At time `T+12j` three cells at `q=p+12j` through `q+2` are
`1, NOT b, 1`. A tick later the pair at `q+1,q+2` is `0,b`.
This is a failure of the [normal beat](MAJORITY_SHIFT.md) exactly
when `b` is high. At the first slot it is a positivity test of the
whole computed count.

The pair at the first slot drives the same serial program and
stationary alarm as on the shifted panel. At the end of the corridor
the arriving bit is `[N>0] XOR (r mod 2)`, where `r` is its length.
The program can apply arbitrary binary Boolean functions with literal
operands and use the current bit as a borrow into arbitrary finite
words. At **all ordinary times** a fixed 193-cell word occurs at the
designated site exactly at the known report time if the final bit
is one. Replacing only the generated comparison with a new bit in
a diagnostic trial gives the exact program and alarm behavior for
that bit. Both initial backgrounds are fixed across all programs,
alternating on the west and blank on the east.

The same unmodified orbit retains the later slots. The memory behind
the two contact cells is clocked by the word `212220212221` once per
slot. With a corridor of length at least three, the first five
memory cells at contact are `h,0,h,h XOR k,(NOT h) AND k`. Relative
to the row that emits `0,b`, the subsequent ordinary writes are

| Elapsed time | Sites | Values |
|---:|---|---|
| 1 | q, q+1 | h, (NOT h) XOR b |
| 2 | q−1, q | k, b AND (NOT h) |
| 3 | q−1 | (NOT h) AND (k OR NOT b) |

These formulas also hold after changing just the emitted bit to
a specified value. At the terminal slot, `b,h,k` are the three
lowest binary digits of `N`. An external reader can identify that
slot independently from a marker four ticks after contact. The
program and first alarm do not use an external decoder.

## An arithmetic mode and a second operand

The other layout has blank exteriors. In increasing ray order,
starting at physical site `−T` and going west, place the four raw
bits `a, NOT a, a, v`. The signed program is unchanged farther east.
The continuation to the west is free. At `T+1+12j`, put
`q=12j−1` and `d=v XOR (a AND (k XOR (m mod 2)))`. The orbit gives

| Sites | Bits |
|---|---|
| q+2, q+1, q, q−1 | a XOR b, 0, NOT h, NOT d |
| q, q+1 one tick later | h XOR d, (NOT h) XOR a XOR b |

Changing **only the generated bit at time T+1, site 1** reverses
the second write at every remaining slot. It reverses the first
write exactly when `k=1`. This conclusion holds at arbitrary
distances along the same orbit, with no further edits. The high
bit of the slot index enables the change to the lower write. No
timing information is used during execution.

## An arbitrary-width memory

At the first emission, the memory runs west from site −2. Prescribe
any finite initial contents there. The low operand `v` sets the
first cell. A preimage of the other cells depends only on `m`, the
mode and the desired memory. In particular, it is independent of
every signed input. Truncating to the requested width and setting
the remaining exterior to zero preserves all the specified results.

At times `T+1+24s`, for `4s ≤ N`, read from site `24s−2` westward.
The actual memory is the result of `s` iterations of the indicated
word. A trit gives the two effective boundary bits in the usual
moving frame.

| Mode a | Chronological word | Low cell per period |
|---:|---|---|
| 0 | 212122021202021201212121 | unchanged |
| 1 | 220202121212012121202021 | complemented |

The single generated-bit intervention at time `T+1` selects the
other word while preserving all initial memory cells. For each
mode, starting from zeros, the first `k+1` dyadic pins encode the
number of periods modulo `2^(k+1)`. A sufficient memory width is
`48·2^k`. These are ordinary cells of one orbit. The residue
decoder is external. The width bound grows exponentially in the
number of digits, and linearly in the represented range.

The sequence length depends on the signed result. Along full
two-slot blocks positive counts have the same first comparison
for a fixed mode. The construction has no unbounded feedback path
that chooses new signed instructions, and the source program is
still a finite list.

## Native checks

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_signed_zero AS 10 --scan
python -m research.general.grid_revisit.grid_revisit_majority_signed_zero AS 11 --scan
python -m research.general.grid_revisit.grid_revisit_majority_signed_zero AS 10 --scan --flip
python -m research.general.grid_revisit.grid_revisit_majority_signed_zero AAEOAOESSS 1100100111 --mode 0 --operand 1
python -m research.general.grid_revisit.grid_revisit_majority_bank AOOOOOOOOOOOOOOOO 10000000000000000 0 10001100
```

The `AS` trial with `10` fires at 40181. Input `11` and the
single-bit edit of the positive trial give no occurrence through
40182. The four-cell trial gives `N=4` and ordinary writes
`10,01,11`. Flipping the initial comparison alone changes them
to `11,00,00`. The bank trial with `N=33` starts from `10001100`
in both runs. The first period writes `10101101` ordinarily and
`00110001` under the diagnostic edit.

## Lean

The namespace is `Rule30.Grid.Revisit.Majority.Signed.Zero`.

* [Track](../../../Rule30/GridRevisitMajoritySignedZeroTrack.lean),
  [gate](../../../Rule30/GridRevisitMajoritySignedZeroGate.lean),
  [clock](../../../Rule30/GridRevisitMajoritySignedZeroClock.lean)
  and [digits](../../../Rule30/GridRevisitMajoritySignedZeroDigits.lean)
  establish the local equations and all slot indices.
* [Layout](../../../Rule30/GridRevisitMajoritySignedZeroLayout.lean)
  and [dock](../../../Rule30/GridRevisitMajoritySignedZeroDock.lean)
  prove `Receiver.arithmetic`, `alarm`, `replace` and `terminal`.
* [Mode](../../../Rule30/GridRevisitMajoritySignedZeroMode.lean),
  [initial image](../../../Rule30/GridRevisitMajoritySignedZeroImage.lean)
  and [control](../../../Rule30/GridRevisitMajoritySignedZeroControl.lean)
  prove `Mode.operation` and `Mode.influence`.
* [Drive](../../../Rule30/GridRevisitMajoritySignedZeroDrive.lean),
  [memory](../../../Rule30/GridRevisitMajoritySignedZeroMemory.lean),
  [loading](../../../Rule30/GridRevisitMajoritySignedZeroLoad.lean)
  and [bank](../../../Rule30/GridRevisitMajoritySignedZeroBank.lean)
  prove `Mode.selected`, `independent`, `install`, `apply` and `residue`.
