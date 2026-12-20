# A countdown that writes an independent register

A [literal adder program](TWENTY_THREE_METER.md) can drive another
register when its pulse counter runs out. The input has two independent
bits of phase q and a data bit b. These sit past the last instruction.
The orbit counts down, subtracting one modulo four from the phase at
each successful visit and preserving the encoded data. At zero a
physical contact changes the register update and emits the data, with
a conditional inversion, on a single ray.

The countdown accepts every natural count. It reaches zero after
arbitrarily many visits on the same moving boundary, with no new
inputs. There is **one terminal write**. The proof gives no next
unbounded countdown after that write. A readout following this
boundary uses a moving schedule. A stationary halt detector and
universal execution remain open.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate 9 --trial
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate --digits 10+ 10+ 11. 00- 10+ 11+ 01+ --trial
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_saturate.py'
```

In the first example the count is given directly. In the second
the seven digit instructions produce it on the orbit. Use a legal
arithmetic prefix, with no debit exceeding the accumulated count.
The stock encoder neither evaluates the arithmetic nor supplies
the terminal date. At most k + 1 probes suffice for k digits.

With q = 3 and b = 0, that second example yields

| Visit tick | Current phase | Data | Zero contact six ticks later | Pair nine ticks later |
| ---: | ---: | ---: | ---: | --- |
| 3984 | 3 | 0 | 0 | 01 |
| 3996 | 2 | 0 | 0 | 11 |
| 4008 | 1 | 0 | 1 | 00 |

The first high is at tick 4014. Six ticks later, site −1892 emits 1.
A **separate diagnostic run** changes just that high to low. The
output becomes 0. The proof of inversion works for every count,
phase and data value. The main orbit runs without edits.

## How the countdown works

The chronological trit words are

| Meaning | Word |
| --- | --- |
| Ordinary pulse Q | `200212201220` |
| High carry H | `200212200020` |
| Underflow Z | `2012221212121212020` |

One fixed 292-ray command uses the selector `11011010010110001`.
In order from east to west, each 0 inserts 14 bits of `0x3e28`
and each 1 inserts 20 bits of `0xf8ba8`, both low bit first.
Either incoming carry with i pulses produces i + 16 pulses followed
by H and Z at the new boundary. The reference time advances by
17 pulses, or 204 ticks. The outgoing profile is therefore

- Z if i = 0
- Q repeated i − 1 times, then H and Z if i > 0

Both cases work on the **same** continuation. Its first two rays in
encounter order have values 0, 1. On any such tape H and Q give
exactly the same entire tape after twelve ticks. Their two different
middle trits cancel in the local Rule 30 update. The first two bits
return to 0, 1, so the next visit can use the same property. At each
visit the pair of pins distinguishes zero, one and at least two.

At the start of a visit put the five low bits in the form

```
2 + 4q + 16 × (b XOR [q = 3])
```

This places the current phase at offsets 2 and 3 from the boundary
and a phase-dependent encoding of the data at offset 4. A positive
visit returns this form with phase q − 1 modulo four and unchanged
b. At zero the five bits instead become

```
3 + 4 × (q XOR 1) + 16 × (b XOR [q = 1])
```

The raw bit at offset 4 is the output. The countdown physically
controls it. The diagnostic intervention makes the zero contact low
six ticks into the final visit. At its end this bit is inverted for
every q and b. Arbitrary material farther west is allowed.

## Initial layout and readings

In the arithmetic form place the 16-bit carry header, k ordinary
800-ray instructions, the 292-ray command, and the five raw register
bits. The patch has 313 + 800k bits. Both exteriors may be zero.
For the direct count form replace the arithmetic prefix by a high
carry header `0xf67f` followed by i copies of `0xf8ba8`. The patch
then has 313 + 20i bits.

For the arithmetic form write i for the count generated from the
k digits. The following table uses ordinary sites, with positive
coordinates to the right. Let j begin at zero.

| Read | Tick | Site | Value |
| --- | ---: | ---: | --- |
| Contact | 540k + 210 + 12j | −99 − 260k + 12j | First high at j = i |
| Output | 540k + 216 + 12i | −96 − 260k + 12i | b XOR [k + i ≡ q + 2 mod 4] |

The initial phase is q. During the arithmetic each digit advances
the phase by 45 decrements, then the countdown command advances it
by 17. The first visit consequently sees q − k − 1 modulo four.
Read the result six ticks and three sites east of the first contact.
This uses a physical first high and requires no external tally
of the pulse count.

For the direct count form the first contact is at tick 210 + 12i
and site −99 − 8i. The result at tick 216 + 12i and site −96 − 8i
is b XOR [i ≡ q + 2 mod 4].

## Why a separate boundary code matters

Suppose a command accepts every ordinary `Running` input of one carry
and every count. Its duration and displacement are fixed. It must
return another `Running` input with just the next three supply bits
common across the results. This gives two useful restrictions.

1. On a supply preserved by one pulse, the only possible count map
   is i ↦ i + K for fixed nonnegative K, with the same output carry
   for all i. Waiting twelve ticks presents the predecessor count
   on exactly the same supply. A zero marker cannot return the first
   three bits and immediately present another valid arithmetic input.
   The sole local exception would require the forbidden trits
   `22200`.
2. On arbitrary stock, let w be the displacement and P = 2^(w + 3).
   If the result at i + P has at least P pulses, it has exactly P
   more pulses than the result at i and the same carry. This rules
   out a count-preserving zero-to-carry branch at that interface.
   A total saturated decrement returning to a pulse-stable supply
   is also impossible there.

These statements concern a specific interface. They leave room for
the new terminal marker Z, the two live control bits and the evolving
stock here. The five-bit register works at all visits. The entire
western tape can vary with the visit number. A stronger exact
restoration is available for any **preselected** visit reachable by
the input, by preparing that many inverse pulses in advance. It
does not prepare a common continuation for an unknown exit time.

## Proof map

All modules have prefix
`Rule30.BobbinRelayRailTwentyThreeParallelField`.

| Ending | Main results |
| --- | --- |
| `Fixed`, `FixedPort` | `Machine.Fixed.altered`, `launch`, `translation` prove the first restriction and supply witnesses for every count. |
| `FixedPower`, `FixedSpan` | `Machine.Fixed.restores`, `everyStock`, `noZero`, `noSaturating` prove the finite-prefix return and second restriction. |
| `Saturate`, `SaturatePlate`, `SaturateRun` | `Saturate.same`, `plate`, `subtract` verify the two pulse actions, command and alternate marker. |
| `SaturateVisit`, `SaturatePin` | `visits`, `physical`, `chosen` give repeated visits and the selected-visit isolation. |
| `SaturateRegister`, `SaturateTrial`, `SaturateBoot` | `active`, `terminal`, `changed`, `resultBit`, `switched` certify the live register, contact experiment and direct launch. |
| `SaturateArithmetic`, `SaturateSignal` | `Arithmetic.literal`, `arrived`, `first`, `answer`, `control` link a literal program to the first contact and written result. |
