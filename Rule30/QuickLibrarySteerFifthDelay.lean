import Rule30.QuickLibrarySteerFifthFront

namespace Rule30.Quick.Seven.Library.Steer.Fifth
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Exact dates follow for four residue classes. A first
discrepancy in class 4 may have one of four delays. -/

def delay (j : Int) (n : Nat) :=
  let k := j/5
  let r := j%5
  (r≤1 ∧ (n:Int)=3*k-1) ∨ (r=2 ∧ (n:Int)=3*k) ∨ (r=3 ∧ (n:Int)=3*k+1) ∨
  (r=4 ∧ ((n:Int)=3*k+1 ∨ (n:Int)=3*k+3 ∨ (n:Int)=3*k+4 ∨ (n:Int)=3*k+5))

def weight (j : Int) := (j+(if j%5=4 then 8 else 0)).toNat

variable {x : Row} {j : Int}

theorem Gap.head (h : Gap x j) (l : 2≤j) : Head x := fun i a => h.left i (by omega)

theorem smaller {d : Int} (l : 2<j) (t : turn (j%5) d) : weight (j+d)<weight j := by
  unfold turn at t
  unfold weight
  by_cases a : j%5=4 <;> by_cases b : (j+d)%5=4 <;> simp only [a,b,↓reduceIte] <;> omega

theorem Gap.arrives (h : Gap x j) (l : 2≤j) : ∃n,delay j n ∧ trip x n := by
  generalize eq : weight j=m
  induction m using Nat.strongRecOn generalizing j x with
  | ind m ih =>
  subst m
  by_cases z : j=2
  · subst j
    refine ⟨0,by unfold delay;omega,fun k a => by omega,?_⟩
    have f : x 2≠true := h.here
    exact Bool.eq_false_iff.mpr f
  obtain ⟨d,t,u⟩ := h.advance
  have w := smaller (by omega) t
  unfold turn at t
  obtain ⟨n,e,a⟩ := ih _ w u (by omega) rfl
  refine ⟨n+1,?_,trip.prev (h.left 2 (by omega)) a⟩
  unfold delay at e ⊢
  omega


theorem Gap.delivery (k : Nat) (h : Gap x (5*k+2)) : trip x (3*k) := by
  obtain ⟨n,e,a⟩ := h.arrives (by omega)
  unfold delay at e
  rw [show 3*k=n by omega]
  exact a

theorem Gap.first (k : Nat) (h : Gap x (5*k+2)) :
    alarm x (15*k+3) ∧ ∀t<15*k+3,¬alarm x t := by
  rw [show 15*k+3=5*(3*k)+3 by omega]
  exact (h.head (by omega)).first (h.delivery k)

theorem Head.silent (h : Head x) :
    (∀t,¬alarm x t) ↔ x=stock := by
  constructor
  · intro f
    have a (n : Nat) : Prefix x n := by
      induction n with
      | zero => exact fun i l => h i (by omega)
      | succ n ih =>
        intro i l
        by_cases r : i<2
        · exact h _ r
        by_cases s : i<n
        · exact ih _ s
        rw [show i=n by omega]
        apply Classical.byContradiction
        intro e
        obtain ⟨m,_,p⟩ := (Gap.arrives (x:=x) (j:=n) ⟨ih,e⟩ (by omega))
        exact f _ (h.first p).1
    funext i
    exact a (i+1).toNat _ (by omega)
  intro eq
  subst x
  have a (n : Nat) : run stock (5*n)=stock := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,run_add,ih,cycle]
  intro t e
  obtain ⟨n,q⟩ := h.exact.mp ⟨t,e⟩
  rw [a] at q
  revert q
  decide

end Rule30.Quick.Seven.Library.Steer.Fifth
