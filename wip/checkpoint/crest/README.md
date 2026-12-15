# Bell Crest research handoff

**Status at interruption.** This is a draft about an auxiliary receiver for a marked cyclic tag system. It does not prove Rule 30 universality or an intrinsic local alarm.

The 13 modules through `CompassBellCrestDrain` were each compiled directly with Lean 4.19.0 against the repository dependencies. The later `CompassBellCrestInstall` draft has not been compiled. No package-wide import check, axiom audit, tests or independent native replay has yet been run for Crest. Do not count these statements among released results.

The prerequisites are the integrated Bell Port, Bridge, Watch Head Contact and Drain packages. To resume, put the 14 `CompassBellCrest*.lean` sources under `Rule30/` in a scratch checkout. Start with `lake build Rule30.CompassBellCrestDrain`, then check and finish Install. The namespace is `Rule30.Rotor.Front.Pair.Compass.Bell.Crest`.

## Intended result

The issue with Bell is that an authentic gate value can recur between instructions. The prior Port receiver suppressed such aliases by taking an external address out to the rear during an append and back to the head. Crest recodes the digits so that a marked singleton coincides with the first return at the current rear. One auxiliary post can always advance toward deeper rays. The post never needs to retreat, compare two stored positions, or be told a tap number. For a fixed table, its credit lies between 0 and six times the maximum appendant width.

`Crest.equivalent` in Drain relates halting of any marked source to the existence of an alarm on the compiled source, under the explicit initialization hypothesis `Ready`. The accepting case proves silence up to the first marked singleton. The rejecting case proves silence forever. The pulse index in this statement is the emission time. The physical cell at its post is read later. Theorem `Ready.arrival` and `Trace.walk` give the site, observation time, order and speed bound.

## Mechanism

* Let j count binary pops. Use shade i equal to 0 for a marked one, 1 for a zero and 2 for any other one. A launch has age `32 × 64^(B+j) × Q` from the Port master. Set the empty quotient to 1 and prepend a bit by `Q = 64 Q' − D`. For a final bit D is `51 + 2i`. Otherwise D is `13 + 2i + 2i'`, using the following shade. The quotient residue modulo 26 becomes `13 − 2i`. Ray 11 physically supplies the head. See Code and Head.
* For nonempty tape w, let `r = B + j + length(w) − 1`. The opening age is strictly greater than half of `416 × 64^r` and at most this value. Equality requires exactly a marked singleton. Each appended bit raises r by one. Drain ensures that a singleton one occurs at the final slot on acceptance, while rejecting computations stay nonempty. See Roof, Schedule and Drain.
* Start at age half of the initial rear limit. Whenever the fixed finite master record matches, follow the physical westbound 01 pairs until the first collision. A continuing pulse writes one at the post, and a collision writes zero. An earlier collision prevents the pulse from reaching the post. The marker rides each new record pulse to its next collision. It stays on its current eastgoing ray between advances. Successive increases of the deepest observed collision occur at doubling ages. See Beam, Record and Site.
* Every genuine command can use the raw head on ray 11 to issue the length of its appendant. The instruction reaches the source after a fixed delay. Each written bit grants six record advances. Trigger when an enabled pulse crosses the post and the credit is already zero. The proof covers every tick between commands. See Events, Band, Credit, Block and Proof.

## What remains external

`wire` currently looks up command openings using the source execution. A branch value comes from the raw row, but the phase of a genuine opening is still supplied externally. The post, the live status of a westbound pulse and the bounded credit are also auxiliary state. No local word in Rule 30 alone has been shown to implement these flags. The board is never edited.

## Next steps

1. Complete the Install invariant and fixed-background encoding with `d = Port.tag (compiled p) (Drain.seed p w)` and `B = scale d`. Link it to `Crest.equivalent`.
2. Replace the opening lookup by a chronological reader. Use the permanent record to locate the first launch. At each opening, use the current-row decoder and actual head bit to compute the next duration. Prove equivalence with `wire`. Such a countdown would still be external.
3. Build a Python reference and native replay using `compass_bell_port.py` for the record and upper clock. A small candidate for testing the mechanism before applying Drain is `Port.Signal.two` on input 1 with B equal to 1 and a short auxiliary record. Check the Ready hypothesis separately. Compare a direct scan of every actual 01 run and all post writes with the predicted levels. Include a rejecting case and a generated singleton.
4. Audit all new public theorems with `#print axioms` and run the repository checks before integrating. The central research problem is to make the delivery and qualification of physical writes intrinsic.

The older interrupted `TransitTogglePrefix.lean` belongs to a separate paused line of work. It is not a dependency of Crest.
