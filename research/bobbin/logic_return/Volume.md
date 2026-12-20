# Bounding every positive representative by one finite comparison

An action of a five-rule Bobbin word records its outgoing write phases
for every finite list of entering phases. Distinct words can induce
the same action. Their **mass** is the number of highs emitted by one
sweep, independent of the entering phase. The question is whether a
single action could be represented with arbitrarily large mass.

A [previous criterion](Power.md) concerned uniform unary countdowns.
The same two survival counts now give a bound for **every** action
with a sufficiently small initial representation. It applies regardless
of how the word is to be used.

## The finite comparison

Let `S(h)` count the length-h phase histories for which one high at
residue zero still has a productive descendant. Productive means
that at least one high would be emitted on the next sweep. Write
`S_k(h)` for the analogous count starting from k copies of that high.

Fix positive h and k. Suppose

    m S(h) < S_k(h).

For every word A of mass m and every word B giving the same action,
[Price.estimate](../../../Rule30/BobbinLogicReturnNormalVolume.lean)
then gives the following bound for any j with `5^j > m`.

    mass(B) + 1 ≤ k^(36 j m).

One may take `k = 5^h`, in which case `S_k(h)` equals `V(h)`, the
number of histories surviving with *some* repetition count. Hence
[Price.all](../../../Rule30/BobbinLogicReturnNormalVolume.lean)
shows that **if** V(h)/S(h) is unbounded then every action has bounded
mass. Unboundedness of that ratio remains open. The short numerical
tests in [Power](Power.md) do not extend the existing unconditional
determination of all [normalized profiles of length at most four](Normal.md).

## Why the comparison applies

Normalize B by listing the high residues after one sweep from an
arbitrary phase p. Changing p by i translates every residue by i.
If that list contains k consecutive threes, the translated list
contains k consecutive copies of 3+i.

An arbitrary prefix ahead of those copies permutes the later entering
histories bijectively. An arbitrary suffix leaves their descendants
intact. So the support of the full word, summed over all five initial
phases, dominates the support of k copies of zero. The same argument
applies to **any** contiguous factor, summing its five translations.
[Price.charge and Price.run](../../../Rule30/BobbinLogicReturnNormalPrice.lean)
state these bounds. Action equality implies equality of support by
the infinite order theorem for productive words. The support of A is
at most `m S(h)` by counting its emitted highs separately. Thus the
hypothesis excludes k consecutive threes in the profile of B, at
every p.

Every letter other than three emits at least one high. A profile with
no run of k threes therefore implies the one-step estimate

    mass(B) + 1 ≤ k (mass(B after p) + 1).

Now follow the [energy shrink argument](../logic_energy/README.md)
for A. If a choice decreases its mass, take that choice. Otherwise all
five choices preserve the mass, so any first step of a shortest route
to a decrease is safe. Each strict decrease takes at most 36j steps.
The finite comparison remains valid because the target mass never
increases. Apply the one-step estimate to B at each of the same phases.
At mass zero both words are unproductive. Multiplying the bounds over
at most 36jm steps gives the estimate.

The proof concerns all possible entering histories, independently of
which of them a single autonomous source run follows. It supplies no
controller regeneration or halt observation.

```sh
lake build Rule30.BobbinLogicReturnNormalVolume
python -m research.bobbin.logic_return.bobbin_logic_return_power --depth 10
```
