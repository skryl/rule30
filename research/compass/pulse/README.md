# A word-wide zero test that drives a counter

Rule 30 tests a word of **any finite length** and uses the result to
write a second register. For an `m`-bit word the test finishes in
`m+2` ticks. Two neighboring cells both contain the answer. One or two
ticks later a physical parity cell contains its old bit XOR the answer.
For a carry, this same pair drives writes at successively more distant
addresses. A written bit becomes the actual input of the next visit to
that address.

The construction repeats on one autonomous orbit. It has two different
return times. Each logical visit has this effect.

| Control word A | Two output cells | Second register B | Time between visits |
|---|---|---|---|
| All zero | 11 | B + 1, with no size bound | P |
| Any other word | 00 | B held at the selected precision | Q |

Both periods are physical return guarantees. They need not be minimal.
There is no instruction applied to the row between visits. The schedule
selects **observations** of the ordinary evolution. P and Q can differ
greatly, and the proof permits other signals between observations.

A is restored to the same value at every visit. In particular this
does not yet test an arbitrary *changing* word. The two periods and the
fixed choice of branch also matter. One cannot use this theorem to
alternate arbitrarily between increment and hold. The zero branch is
an aligned segment of the single-seed [scan](../../watch_head/contact/README.md).
The pulse test adds a family of raw inputs that can suppress its writes.
There is no general halting test or universality claim here.

## How one word blocks both copies

Number rays so that ray `j` is ordinary site `j+t` at tick `t`. If
`x` is the row in these coordinates, the next value at `j` is

```text
x[j] XOR (x[j+1] OR x[j+2]).
```

Start a signal with a high bit at ray D. In order away from D, place
bit number `i` (starting at 1) at `D−2i`. Place a copy immediately
below it at `D−2i−1` if `i` is even, and zero there if `i` is odd.
The copies require no logic involving any other input. Ray `D−1`
starts at zero. Write `K=m+2` and `W=D−2K`.

Compare with a separate reference row, identical below D and blank
at and above D. In the absence of blockers the incoming signal gives
11 on W and W+1. Otherwise let `i` be the first high bit and
`j=D−2i`. At tick `i` the pair on `j,j+1` is 01 in the real row
and 10 in the reference. Their OR is identical. Moreover ray `j−1`
is now high in both rows. It was set to the appropriate parity for a
neighbor of a high bit that toggles it each tick. The next update
therefore agrees all the way through `j−1`. The light cone then
guarantees agreement through W+1 at the decision. The rest of the
word and all the data below it can be arbitrary in this argument.

[CompassPulseMask.lean](../../../Rule30/CompassPulseMask.lean) proves the
collision. [CompassPulseWord.lean](../../../Rule30/CompassPulseWord.lean)
gives the input layout, raw-bit theorem and suppression for every
nonzero word. These results use no search table.

## Loading and reading the receiver

The input patch has blank left and right exteriors. Let `R(i)` be the
distance of address `i` of the single-seed train. Pick any address with
`R(i) ≥ 2K+2`. Such an address exists since `R(i)>i`.
Use the following positions.

| Quantity | Definition |
|---|---|
| Counter period P | `2^i` |
| L | `floor((R(i)−2)/2)` |
| Pulse source D | `−2(L−K)` |
| Flag W | `−2L` |
| Register tap j | `−R(i+j)` |
| Parity cell r | Tap 0, either W−2 or W−3 |
| Lower boundary for precision h | `f=−R(i+h)` |
| Guaranteed idle period Q | `2^(−f−1)` |

Prepare the ordinary single-seed phase at `P(B+1)+L−K`.
It has the source at D and a gap between the source and r.
The finite encoder chooses compensating initial contents for the
receiver so that at tick K the **reference** has the following form.

* From W+2 upward, it is the result of running the panel alone for K ticks.
* From r+1 to W+1, it is blank.
* From f through r, it is the aligned counter phase at `P(B+1)+L`.

This takes a finite inverse sweep with the right exterior fixed.
The actual installation keeps this preparation on `[f,D)` and uses
the ordinary launch elsewhere. Neither the source phase nor the inverse
sweep tests whether A is zero. The bias does depend on A and B. The
raw panel preserves every input bit independently. On a zero word the
entire row is exactly the ordinary launch. With the source removed,
both output cells stay low at the decision for every A.

The register is stored in physical phase digits. The parity tap is the
complement of B's low bit. Higher taps can be decoded by calibrated
comparisons. At a decision the register contents through r are
independent of A for fixed geometry and B. On the zero branch any
number of digits can be read. On the other branch only the chosen
precision is guaranteed. The uniform encoding takes enough digits for
the **whole initial B**, with no bound on that input. Deeper cells can
still change between idle visits.

[Layout](../../../Rule30/CompassPulseLayout.lean), [load](../../../Rule30/CompassPulseLoad.lean),
[gate](../../../Rule30/CompassPulseGate.lean), [read](../../../Rule30/CompassPulseRead.lean)
and [encoding](../../../Rule30/CompassPulseEncoding.lean) formalize these facts.

## The physical write and the next read

Let Z be either copy of the flag, p the parity cell and c its next
neighbor down. The literal result at r after one tick for separation
two, or two ticks for separation three, is `p XOR Z`. At tick two the
other cell contains `c XOR (Z AND NOT p)`. This is a two-bit increment
of `(1−p)+2c` when Z is high. The second output is a local arithmetic
result. It need not be the second calibrated tap of B.

For tap j, the space strictly between W and the tap is clear exactly
when `2^j` divides `B+1`. In that case let `u=(B+1)/2^j`.

* The tap starts at `u mod 2`, the complement of the old logical digit.
* After half the distance from W, rounded up, its raw value is
  `(u mod 2) XOR Z`.
* Its next read uses that exact value. On the enabled branch this
  happens `2^j` visits later, with no intervening access to the same
  address. In the idle case the address is read again on the next visit.

On the enabled orbit, both old-bit polarities occur at arbitrarily late
decisions and arbitrarily distant taps. A carry may outlast a base
period. The proof bounds its arrival by the next read of its own tap.

Two separate counterfactual checks establish local dependence. Replacing
only the pair of decision cells by its opposite reverses every addressed
write. After a write, replacing the receiving cell and anything below it
would make the next read take the replacement bit while the higher rays
remain unchanged. Neither intervention occurs in the autonomous run.

[Socket](../../../Rule30/CompassPulseSocket.lean), [cycle](../../../Rule30/CompassPulseCycle.lean),
[path](../../../Rule30/CompassPulsePath.lean), [carry](../../../Rule30/CompassPulseCarry.lean)
and [handoff](../../../Rule30/CompassPulseHandoff.lean) give the proofs.
Key results in `Rule30.Rotor.Front.Pair.Compass.Pulse.Job` are
`operation`, `selected`, `visit`, `nearest`, `handoff` and `unbounded`.

## Independent replay

```sh
python3 -m research compass_pulse 000 7 --rounds 5 --precision 5
python3 -m research compass_pulse 1 3 --width 2 --rounds 1
python3 -m unittest discover -s tests -p test_compass_pulse.py
```

The first example has K=5 and P=64. At ticks 5 and 69 the raw tap
words are `00010` and `10101`, decoding to 7 and 8. At tick 5 the
flag pair is 11. Its first four crossing writes are `1110`.
The second example has K=3 and Q=32768. Its two digits hold 3 and
the flag pair is 00 at both decisions.

The CLI picks the first sufficient address. `Job.encoded` uses the
simple sufficient bound from the Lean encoder. `--rounds 0` checks
the first decision and writes without waiting for the potentially
very long return. Each replay uses one exact light cone in the native
runner when available. The separate test suite also checks reference
runs and diagnostic edits. An independent AVX-512 replay covered all
1,022 combinations of words of lengths 0 through 8 and both starting
parities at precision two for the first decision. That finite check is
separate from the Lean results for all lengths and visit counts.
