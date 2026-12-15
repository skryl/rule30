import Rule30.TwoQuickSharp

/-!
A third sample allows detection. If all three are on site 1, a
span of 22 ticks is necessary and sufficient. Site 2 requires 25.
The lower bounds allow arbitrary predicates of the three samples.
-/
namespace Rule30.Two.Quick.Sparse
open Rule30.Quick.Islands
open Rule30.Quick.Islands.Signal

def span (b : Bool) := if b then 25 else 22
def except (b : Bool) (i j : Nat) :=
  b=false ∧ ((i=2 ∧ j=11) ∨ (i=7 ∧ j=21) ∨ (i=8 ∧ j=17))

instance (b : Bool) (i j : Nat) : Decidable (except b i j) := by
  unfold except;infer_instance

def triples (b a c e : Bool) (i j : Nat) :=
  (matching (sample b) a &&& matching (sample b >>> i) c &&&
    matching (sample b >>> j) e) % 2^480

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 512

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
private theorem covers :
    ∀ b a c e : Bool, ∀ i j : Fin 25,
      0<i.val → i.val<j.val → j.val<span b →
        (except b i.val j.val → ¬(a=true ∧ c=true ∧ e=true)) →
          triples b a c e i.val j.val≠0 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem impossible :
    ∀ a b v c d w : Bool,
      let x := (stack 240 (slot a b v) (slot c d w)).1
      (x &&& (x >>> 2) &&& (x >>> 11)) % 2^240=0 ∧
      (x &&& (x >>> 7) &&& (x >>> 21)) % 2^240=0 ∧
      (x &&& (x >>> 8) &&& (x >>> 17)) % 2^240=0 := by
  decide +kernel

set_option exponentiation.threshold 1024

theorem absent {P : Plan} {V : Nat → Bool} {X : Nat → Row}
    (h : series P V X) {i j : Nat} (q : except false i j) (t : Nat) :
    ¬(X t 1=true ∧ X (t+i) 1=true ∧ X (t+j) 1=true) := by
  let k := t/240
  let r := t%240
  have l : r<240 := by unfold r;omega
  let x := (pair P V k).1
  have e : (x &&& (x >>> i) &&& (x >>> j)) % 2^240=0 ∧ j<240 ∧ i<j := by
    have y := impossible (P k).first (P k).second (V k)
      (P (k+1)).first (P (k+1)).second (V (k+1))
    rcases q.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨y.1,by decide,by decide⟩
    · exact ⟨y.2.1,by decide,by decide⟩
    exact ⟨y.2.2,by decide,by decide⟩
  have a := congrArg (fun z : Nat => z.testBit r) e.1
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.add_comm i r,Nat.add_comm j r,decide_eq_true l,Bool.true_and] at a
  have tr : t=240*k+r := (Nat.div_add_mod _ _).symm
  rw [tr,Nat.add_assoc,Nat.add_assoc,(cover h k r (by omega)).1,
    (cover h k (r+i) (by omega)).1,(cover h k (r+j) (by omega)).1]
  rintro ⟨u,v,w⟩
  unfold x at a
  rw [u,v,w] at a
  simp at a

private theorem marked (x : Nat) (b : Bool) {i : Nat} (l : i<480) :
    (matching x b).testBit i=true ↔ x.testBit i=b := by
  cases b
  · rw [matching,if_neg (by decide),Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show i<720 by omega),Bool.xor_true]
    simp
  rfl

theorem overlap (b a c e : Bool) {i j : Nat} (p : 0<i) (q : i<j) (l : j<span b)
    (h : except b i j → ¬(a=true ∧ c=true ∧ e=true)) :
    ∃ t, run (board 0 1) t (site b)=a ∧ run (board 0 1) (t+i) (site b)=c ∧
      run (board 0 1) (t+j) (site b)=e := by
  have upper : span b≤25 := by cases b <;> decide
  have nz : triples b a c e i j≠0 :=
    covers b a c e ⟨i,by omega⟩ ⟨j,by omega⟩ p q l h
  obtain ⟨k,u⟩ : ∃ k,(triples b a c e i j).testBit k=true := by
    apply Classical.byContradiction
    intro bad
    apply nz
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun w => bad ⟨k,w⟩)
  rw [triples,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨g,u⟩ := u
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,marked _ _ g,
    marked _ _ g,marked _ _ g,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm i k,Nat.add_comm j k] at u
  refine ⟨1440+k,?_⟩
  rw [sampled _ _ (by omega),Nat.add_assoc,Nat.add_assoc,
    sampled _ _ (by omega),sampled _ _ (by omega)]
  exact ⟨u.1.1,u.1.2,u.2⟩

theorem no_short (b : Bool) {i j : Nat} (p : 0<i) (q : i<j) (l : j<span b)
    (f : Bool → Bool → Bool → Prop) :
    ¬∀ x y, (∃ t, f (run (board x y) t (site b)) (run (board x y) (t+i) (site b))
      (run (board x y) (t+j) (site b))) ↔
      Halts (Two.step program) (stopped program) (source x y) := by
  intro h
  obtain ⟨t,m⟩ := (h 0 0).mpr ((classification 0 0).mpr rfl)
  have bad : except b i j → ¬(run (board 0 0) t (site b)=true ∧
      run (board 0 0) (t+i) (site b)=true ∧ run (board 0 0) (t+j) (site b)=true) := by
    intro a
    have e := a.1
    subst b
    exact absent (normal (installed 0 0)) a t
  obtain ⟨s,u,v,w⟩ := overlap _ _ _ _ p q l bad
  have a := (h 0 1).mp ⟨s,by rwa [u,v,w]⟩
  exact absurd ((classification 0 1).mp a) (by decide)

/-- Choice of column and delay for the second sample can depend
on the first observation. This still cannot suffice. -/
theorem no_adaptive (b : Bool) (col : Bool → Bool) (delay : Bool → Nat)
    (f : Bool → Bool → Prop) :
    ¬∀ x y, (∃ t, let a := run (board x y) t (site b);
                    f a (run (board x y) (t+delay a) (site (col a)))) ↔
      Halts (Two.step program) (stopped program) (source x y) := by
  intro h
  obtain ⟨t,q⟩ := (h 0 0).mpr ((classification 0 0).mpr rfl)
  let a := run (board 0 0) t (site b)
  let z := run (board 0 0) (t+delay a) (site (col a))
  have g : delay a≠0 ∨ b≠col a ∨ a=z := by
    by_cases l : delay a=0
    · by_cases m : b=col a
      · exact .inr (.inr (by unfold z;rw [l,←m,Nat.add_zero]))
      exact .inr (.inl m)
    exact .inl l
  obtain ⟨s,u,v⟩ := arbitrary _ _ _ _ _ g
  have w := (h 0 1).mp ⟨s,by dsimp only;rw [u,v];exact q⟩
  exact absurd ((classification 0 1).mp w) (by decide)

end Rule30.Two.Quick.Sparse
