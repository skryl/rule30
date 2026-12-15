import Rule30.DoubleWideShortTests

/-!
Within the current nine-tick window, at least six adaptive queries
are necessary even for joint zero. A fixed set recovering both flags
must contain at least seven positions. These lower bounds already
hold for the base mask. The adaptive lower bound allows queries in
arbitrary order and allows repeated positions.
-/
namespace Rule30.Double.Wide.Tests

private def Separates (p : Trace) (u v : Nat) :=
  ¬∀ i, p i=true → literal u i=literal v i

private theorem Separates.cut {p : Trace} {u v : Nat} (h : Separates p u v)
    (i j : Fin 9) (e : ∀ k, literal u k≠literal v k → k=i ∨ k=j) :
    1≤(p i).toNat+(p j).toNat := by
  by_cases a : p i=true
  · simp [a]
  by_cases b : p j=true
  · simp [b]
  exfalso
  apply h
  intro k hk
  by_cases g : literal u k=literal v k
  · exact g
  rcases e k g with rfl|rfl <;> contradiction

private theorem total (p : Trace) : (List.finRange 9).countP p=
    (p 0).toNat+(p 1).toNat+(p 2).toNat+(p 3).toNat+(p 4).toNat+
      (p 5).toNat+(p 6).toNat+(p 7).toNat+(p 8).toNat := by
  have eq (b : Bool) : (if b=true then 1 else 0)=b.toNat := by cases b <;> decide
  rw [show List.finRange 9=[0,1,2,3,4,5,6,7,8] by decide]
  simp only [List.countP_cons,List.countP_nil,eq]
  omega

/-- On the joint word, distinguishing 105 and 489 forces taps 7 and 8.
The other six contrasts force at least two taps in each of the
disjoint triples 2,3,4 and 0,5,6. -/
theorem six_required {k : Nat} {f : Trace → Nat} (queries : Reads k f)
    (correct : ∀ s t, 8≤t → (f (window s t)=3 ↔ label s t=3)) : 6≤k := by
  obtain ⟨p,n,path⟩ := queries.path (literal 233)
  obtain ⟨yes,a,b,c,d,e,g,h,i,_⟩ := examples
  have accept : f (literal 233)=3 := by
    obtain ⟨s,t,l,r,v⟩ := yes
    rw [← r]
    exact (correct s t l).mpr v
  have cut {w v : Nat} (test : Seen w v) (no : v≠3) : Separates p 233 w := by
    obtain ⟨s,t,l,r,z⟩ := test
    intro same
    rw [path _ same,← r] at accept
    exact no (z.symm.trans ((correct s t l).mp accept))
  have c7 := (cut a (by decide)).cut 7 7 (by decide)
  have c8 := (cut b (by decide)).cut 8 8 (by decide)
  have c23 := (cut c (by decide)).cut 2 3 (by decide)
  have c24 := (cut d (by decide)).cut 2 4 (by decide)
  have c34 := (cut e (by decide)).cut 3 4 (by decide)
  have c56 := (cut g (by decide)).cut 5 6 (by decide)
  have c05 := (cut h (by decide)).cut 0 5 (by decide)
  have c06 := (cut i (by decide)).cut 0 6 (by decide)
  rw [total] at n
  omega

/-- With a fixed support six distinct coordinates are forced
individually, and at least one of taps 2 and 3 is necessary. -/
theorem seven_required {p : Trace} {f : Trace → Nat} (uses : Uses p f)
    (correct : ∀ s t, 8≤t → f (window s t)=label s t) :
    7≤(List.finRange 9).countP p := by
  obtain ⟨jointTest,a,b,c,_,e,_,_,_,singleTest,g,h,i⟩ := examples
  have answer {u v : Nat} (test : Seen u v) : f (literal u)=v := by
    obtain ⟨s,t,l,r,z⟩ := test
    rw [← r,correct s t l,z]
  have cut {u v x y : Nat} (left : Seen u x) (right : Seen v y)
      (ne : x≠y) : Separates p u v := by
    intro same
    exact ne ((answer left).symm.trans ((uses _ _ same).trans (answer right)))
  have c7 := (cut jointTest a (by decide)).cut 7 7 (by decide)
  have c8 := (cut jointTest b (by decide)).cut 8 8 (by decide)
  have c23 := (cut jointTest c (by decide)).cut 2 3 (by decide)
  have c0 := (cut singleTest g (by decide)).cut 0 0 (by decide)
  have c4 := (cut singleTest h (by decide)).cut 4 4 (by decide)
  have c5 := (cut singleTest i (by decide)).cut 5 5 (by decide)
  have c6 := (cut singleTest e (by decide)).cut 6 6 (by decide)
  rw [total]
  omega

theorem optimal :
    Reads 6 inspect ∧ Uses support inspect ∧ (List.finRange 9).countP support=7 ∧
    (∀ s t, 8≤t → inspect (window s t)=label s t) ∧
    (∀ k f, Reads k f → (∀ s t, 8≤t → (f (window s t)=3 ↔ label s t=3)) → 6≤k) ∧
    (∀ p f, Uses p f → (∀ s t, 8≤t → f (window s t)=label s t) →
      7≤(List.finRange 9).countP p) :=
  ⟨inspect_six,inspect_seven.1,inspect_seven.2,inspect_window,
    fun _ _ => six_required,fun _ _ => seven_required⟩

end Rule30.Double.Wide.Tests
