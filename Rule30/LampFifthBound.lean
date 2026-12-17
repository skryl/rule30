import Rule30.LampFifthRun

/-!
Each of the four possible substitution dates is necessary. No
predictor reading three arbitrary sites on tick two can select a valid
date for every eligible input, even if all seven dates are allowed.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Candidate)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

abbrev Can (u : Row) (i : Int) (t : Nat) :=
  run u t i≠run u (t-1) i ∧ Through (copy u i t) t

def Predicts (f : Row → Nat) : Prop :=
  ∀ x, Candidate x → let t := f (run (row x) 2)
    1≤t ∧ t≤7 ∧ Can (row x) 5 t

def Reads (s : List Int) (f : Row → Nat) : Prop :=
  ∀ u v, (∀ i∈s, u i=v i) → f u=f v

theorem predicts : Predicts date := by
  intro x p
  obtain ⟨a,b⟩ := future (run (row x) 2)
  refine ⟨by omega,b,(works_iff p.1.1 4 b).mp ?_⟩
  rw [physical p.1.1]
  exact correct p

theorem reads : Reads [2,3,5,6] date := by
  intro u v r
  rw [date,date,r 2 (by decide),r 3 (by decide),r 5 (by decide),r 6 (by decide)]

variable {f : Row → Nat} {s : List Int} {x y : Nat}

theorem Predicts.sound (h : Predicts f) (p : Candidate x) :
    let t := f (run (row x) 2)
    1≤t ∧ t≤7 ∧ works x 4 t=true := by
  obtain ⟨a,b,c⟩ := h x p
  exact ⟨a,b,(works_iff p.1.1 4 b).mpr c⟩

private theorem only (h : Predicts f) (x d : Nat)
    (q : Candidate x ∧ ∀ t : Fin 8, 1≤t.val → works x 4 t.val=true → t.val=d) :
    f (run (row x) 2)=d := by
  obtain ⟨a,b,c⟩ := h.sound q.1
  exact q.2 ⟨_,Nat.lt_succ_of_le b⟩ a c

theorem required (h : Predicts f) :
    f (run (row 4375) 2)=3 ∧ f (run (row 235) 2)=4 ∧
    f (run (row 291) 2)=5 ∧ f (run (row 135) 2)=7 := by
  exact ⟨only h _ _ (by decide +kernel),only h _ _ (by decide +kernel),
    only h _ _ (by decide +kernel),only h _ _ (by decide +kernel)⟩

private abbrev Pair (x y z : Nat) :=
  Candidate x ∧ Candidate y ∧ sweep x 2 ^^^ sweep y 2=z ∧
  ∀ t : Fin 8, 1≤t.val → works x 4 t.val=true → works y 4 t.val=true → False

private theorem need (h : Predicts f) (r : Reads s f) (x y z : Nat) (q : Pair x y z) :
    ∃ i : Nat, (1:Int)+↑i∈s ∧ z.testBit i=true := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,e,k⟩ := q
  obtain ⟨l,w,u⟩ := h.sound a
  have v := (h.sound b).2.2
  have same : f (run (row x) 2)=f (run (row y) 2) := by
    apply r
    rw [a.1.1.partial _ (by decide),b.1.1.partial _ (by decide)]
    intro j m
    by_cases t : j≤0
    · rw [left _ _ t,left _ _ t]
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=(1:Int)+↑i := ⟨(j-1).toNat,by omega⟩
    have no : z.testBit i=false := Bool.eq_false_iff.mpr (fun p => bad ⟨i,m,p⟩)
    rw [←e,Nat.testBit_xor] at no
    rw [right,right]
    cases a : (sweep x 2).testBit i <;> cases b : (sweep y 2).testBit i <;> simp_all
  rw [←same] at v
  exact k ⟨_,Nat.lt_succ_of_le w⟩ l u v

private theorem support (i z : Nat) (q : z<512) (p : z.testBit i=true) : i<9 := by
  apply Nat.lt_of_not_ge
  intro g
  have a : z<2^i := Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (by decide : 0<2) g)
  exact Bool.noConfusion ((Nat.testBit_lt_two_pow a).symm.trans p)

/-- Each of four disjoint sets must have a representative. -/
theorem minimum (h : Predicts f) (r : Reads s f) : 4≤s.length := by
  obtain ⟨i,a,p⟩ := need h r 2531 2555 74 (by decide +kernel)
  obtain ⟨j,b,q⟩ := need h r 603 631 132 (by decide +kernel)
  obtain ⟨k,c,u⟩ := need h r 2439 2539 272 (by decide +kernel)
  obtain ⟨m,d,v⟩ := need h r 2535 2539 32 (by decide +kernel)
  have ai : i=1 ∨ i=3 ∨ i=6 :=
    (show ∀ w : Fin 9, (74:Nat).testBit w.val=true →
      w.val=1 ∨ w.val=3 ∨ w.val=6 by decide) ⟨i,support _ _ (by decide) p⟩ p
  have bj : j=2 ∨ j=7 :=
    (show ∀ w : Fin 9, (132:Nat).testBit w.val=true →
      w.val=2 ∨ w.val=7 by decide) ⟨j,support _ _ (by decide) q⟩ q
  have ck : k=4 ∨ k=8 :=
    (show ∀ w : Fin 9, (272:Nat).testBit w.val=true →
      w.val=4 ∨ w.val=8 by decide) ⟨k,support _ _ (by decide) u⟩ u
  have dm : m=5 :=
    (show ∀ w : Fin 9, (32:Nat).testBit w.val=true →
      w.val=5 by decide) ⟨m,support _ _ (by decide) v⟩ v
  have nd : ([(1:Int)+↑i,(1:Int)+↑j,(1:Int)+↑k,(1:Int)+↑m] : List Int).Nodup := by simp;omega
  apply LampRenew.size _ s nd
  intro w g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl <;> assumption

end Rule30.Quick.LampFifth
