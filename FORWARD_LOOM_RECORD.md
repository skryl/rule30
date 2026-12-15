# A generated Queue launch and a physical record comparison

`Rule30.ForwardLoomRecordWeights` proves the coupling. The source
namespace is `Rule30.SparseTag.Record`. Use the same periodic western
tail, blank eastern tail and stationary 65-cell detector as in
[Balance](FORWARD_LOOM_BALANCE.md).

Take any word x of U and D, including the empty word. Use the literal
fourteen-slot input frames

    (E if b else D) x E

with one high bit at slot 7 for U, 1 for D or 10 for E, counted from
zero. Let N = 14 (|x| + 2), i = N + 3 and a = 3i. The cyclic tag
program and mark at phase 3 are unchanged. The terminal condition is

    b = 1 or rank(D x) ≠ 0.

Start the signed accumulator at 0 for D. A subsequent U subtracts 1
and a subsequent D replaces z by −1−z. If b is zero and the signed
result vanishes, commands continue forever. `source`, `perpetual`
and `prior` certify these statements.

## One physical contact

`code age` contains the complete raw launch in its upper part.
An inverse construction below the sampled ray uses the earlier
boundary pairs. `Balance.Station.dummy` permits replacing the entire
upper argument of the final board in this construction by a dummy.
No query of the future contact bit is needed. The inverse can still
depend on the input, including its leading frame. Only the script,
threshold, reference and time are independent of b.

The reference and polarity come from the length-only phase choice in
[Phase](FORWARD_LOOM_PHASE.md). The raw strobe period is 2^28. The
strobe count z is a weighted sum of literal frames in x E. Number
those frames by j starting at zero.

| Letter | A | B |
| --- | ---: | ---: |
| U | 2513173629220 | 1198374 |
| D | 2513169434932 | 1198388 |
| E | 2515316918564 | 1199396 |

    z = 2^a (2343 + Σ B_j 2^(12 + 21j))
        − (2515316918565 + Σ A_j 2^(42 + 42j))

`fixed` proves this formula. It supplies the age of the receiver in
advance. It does not wait for a general parse event. The contact at
ordinary time t = z 2^28 is the actual moving raw tap at a+1.
For b = 1 this is the first generated marked command, with the full
payload at i. For b = 0 the very same time is strictly inside the
command at N+1, processing the generated D's one. No full tape can
parse at any command address in that branch at the sample time.
See `contact`, `sampled`, `parse` and `interval`. The latter claim
does not prevent a later mark.

## What moves after contact

Use the guard of B = `Duel.budget N` complementary pairs and a
polarity correction dash if the length's polarity is false. The
record starts with one true test. A U contributes four true tests.
A D contributes four false tests and a dash. Append one dash per U
at the end. Literal instructions depend on the corresponding frame
alone. The installer never computes signs, running values, arm
lengths or comparison results for the script.

For any prefix u of x, stop after its instructions, before the final
dashes. Let c be the accumulated number of matches since the end of
the guard, including the initial true test. Let d be the running bit
after the prefix. The prefix physically implements

    c − 2|u| = b + 2 (if d then −rank(D u) else rank(D u)).

`history` and `accumulator` give the first discrepancy on the
corresponding moving ray, including its exact phase, and the
neighboring bit 1−d. Its time relative to contact is the base transit
time of those expanded commands, including guard and correction,
plus 918 (B+c) and the bit-dependent entry wait. The same prefix
claim holds inside a longer record. These discrepancies are
intermediate signals. The alarm is the fixed word at sites −64…0
tested on every ordinary tick from the beginning.

Set r = 2B + 4|x| + 1, g = |x| plus the possible correction dash
and k = B + 2|x|. At contact the pin is at absolute position
1165 + 24732r + 288g. Write T = 1085 + 80163r + 954g + 4203k.
These lengths depend only on N. The pin comes from the raw ray
at position pin − t at time zero. When rank(D x) vanishes the
detector fires exactly at t + T + 1224 if b is one and never if b
is zero. Flipping just the sampled pin at t exchanges the outcomes.
At t + T + 612 the bit at absolute site 612 is b. Flipping only this
later bit exchanges the outcomes again. See `geometry`, `returnTime`,
`single`, `intervention`, `edge` and `exchangeTime`.

For arbitrary signed rank, `detects` proves all-time equivalence
of the detector with reaching the mark. `observer` relates this
to the external raw reader, which is absent from the detector.
`initialized` proves a positive-duration simulation on the family.
The steps follow actual raw launches. A mark may precede the alarm.

## A length-only strobe

For the subfamily x = U^(m+1) D U^n, use `code common` instead.
The strobe count as well as the geometry now depends only on N.
The installer uses the same literal instructions for all m and n.
`uniform` and `uniformStart` give the detector and simulation.
The signed value is m−n. On ties the sample is exactly as above.
Off ties the detector reports for either value at the pin.
`unique` classifies all parses at this strobe. Only the central
reference with b = 1 has a complete parse.

`forward_loom_record.py` computes the layout symbolically. Its
tests compare weighted schedules against raw command states and
the alarm condition against independent tag runs. The full orbits
have impractical sizes. The all-time and intervention claims above
come from Lean. This covers a decidable family, with no claim of a
general halt signal or universality.
