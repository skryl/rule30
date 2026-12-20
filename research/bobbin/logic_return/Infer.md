# What the middle word must reproduce

The [direct two-stack design](Direct.md) has two words to renew.
During the echo, each low digit must move to the second stack and
the process must work again on the next digit. We can search for
the **middle control M and the storage unit V together**, without
fixing the passive path between them. This tests many choices of
how the words are encoded and which side of the stack supplies
the new units.

For each of the [163 divider pairs](tail_family.txt), there is
**no compatible pair of normalized masses at most ten each** in
this test. Longer words, other divider pairs, changing controls
and nonrepeated storage codes remain open. This is a finite native
search. Lean proves the underlying word equations and their
normalization. These concern the five-rule Bobbin source.

## Conditions

Let X₀ and X₁ be the phase paths immediately after an active pop.
The pending stack consists of copies of V. For each incoming digit
dᵢ we allow the middle to deposit any number aᵢ from 0 to dᵢ. The
terminal would supply the remaining dᵢ − aᵢ copies. Both sides
append the same unit so the order of these deposits is immaterial.

For each branch i require the following two transformations, with
the [one-sweep comparison](Fold.md) of returning words.

| Entering path | Word | Exiting path | Returned word |
| --- | --- | --- | --- |
| Xᵢ | M | Pᵢ | M Vᵃⁱ |
| Pᵢ | V | Pᵢ | V⁵ |

The Pᵢ are unknown. The test leaves the terminal, the change of
stacks and the end branch unconstrained. The second row guarantees
the same boundary phases for arbitrarily many V units. The units
must emit at least one high each under cursor zero. Otherwise all
counts become identical after one sweep.

## Inferring the paths

Write the cursor-zero result of M as a phase q and word W. The
cursor-zero result of V must have phase zero by the second row,
so just call its word Z. Any pair q and W can be spelled by a
literal M. The masses are the lengths of W and Z. This allows
unbounded runs of silent 3 residues in the original words.

Suppose Xᵢ starts with x and has tail s. Apply s followed by
one extra zero phase to W with each residue increased by x
modulo five. The final word must equal W followed by aᵢ copies
of Z shifted by q. The last exit phase must equal q. Put x + q
in front of the other exit phases to obtain Pᵢ. In particular
both trials must give the same q.

The [Lean equivalences](../../../Rule30/BobbinLogicReturnCallsAgesDirectInfer.lean)
are `Fold.deposit` for the first row and `Fold.storage` for the
second. The second repeats the same test with Pᵢ, Z and zero
shift, requiring five complete copies of Z and precisely the
same Pᵢ. For the original storage unit 2 the normalized Z is 1.

## Searching short normalized words

All emissions from an input prefix remain prefixes on every
extension. While extending W, both emitted prefixes must agree
where they overlap. They also have to agree with the chosen part
of W. An overhang forces the next digit. Once W is complete,
the part beyond W in either output fixes Z as soon as its
length is known, unless both aᵢ are zero. In that case the
[scanner](fold_search.cpp) searches for Z separately using the
same prefix rule. It caches by the unordered pair of Pᵢ.

```sh
cd research/bobbin/logic_return
g++ -O3 -march=native -std=c++17 fold_search.cpp -o /tmp/fold-search
/tmp/fold-search 10 10 <tail_family.txt
cd ../../..
python -m unittest tests.python.bobbin.test_bobbin_logic_return_fold_search
lake build Rule30.BobbinLogicReturnCallsAgesDirectInfer
```

With both limits ten, the run produced these counts.

| Test | Count |
| --- | ---: |
| Family rows | 163 |
| Nonempty W passing both prefix and exit-phase checks before resolving Z | 56 |
| Of those, returns with no deposit | 26 |
| Positive deposits compatible with the original Z = 1 before the storage test | 2 |
| Distinct passive pairs needing a separate Z search, including empty W | 161 |
| Simultaneous solutions | 0 |

The [tests](../../../tests/python/bobbin/test_bobbin_logic_return_fold_search.py)
compare the native results with an independent literal replay,
including successful examples using a multiplying route for
both inputs. Those examples test the two rows in isolation.

## Allowing the middle control to change without restriction

The first row of the test can return any word at all. In particular
the controller may change every time and the next controller need
never have occurred before. The stronger freedom comes at the cost
of choosing Z before the search. For **Z = 1**, the original
storage unit, no middle of mass at most ten works on a pair among
the 163. This already fails at the level of the passive multiply,
even if we ignore both the next controller and how to supply the
new copies of the unit.

[Fold.mobile](../../../Rule30/BobbinLogicReturnCallsAgesDirectMobile.lean)
proves the exact test for this relaxation. If W is the normalized
middle and q its cursor shift, the first passive cursor is x + q.
The remaining passive path is the exit history of W shifted by x
under s. Check that this path preserves the unit's history and
gives five copies, using the same final normalization as before.

```sh
cd research/bobbin/logic_return
g++ -O3 -march=native -std=c++17 fold_mobile.cpp -o /tmp/fold-mobile
/tmp/fold-mobile 10 1 <tail_family.txt
grep '^112 ' tail_family.txt | /tmp/fold-mobile 10 11
cd ../../..
lake build Rule30.BobbinLogicReturnCallsAgesDirectMobile
```

The [mobile scan](fold_mobile.cpp) tests every W with all five q.
It carries the first twelve exit phases incrementally through a
pair of six-sweep tables. When the passive unit has lost all
descendants or changed a phase, the current combination is impossible.
Adding letters to W can change that history, so this does **not**
prune extensions of W.

The first run covers 1,989,746,053 choices of family row and W.
For 260,465,997 of these at least one shift preserves both prefixes
of six sweeps past the first and still has live descendants. Through
twelve such sweeps 631,894 triples of family, W and q survive. None
passes both entire paths. The second command illustrates selecting a
different normalized unit and limiting the scan to one divider pair.
