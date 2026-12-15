import Rule30.TwoColumnRouteLimit

/-! Matching lower bounds at every entry label and every positive capacity. -/
namespace Rule30.Two.Column.Path.Route
open Ray (Table Label State)
open Reach.First (atStep)
variable {m : Nat} {p : Table m} {q r z : Label m} {s : State m} {h : Nat}

theorem previous (v : ¬stopped p s) (a : atStep p (step p s) h) :
    atStep p s (h+1) := by
  refine ⟨a.1,?_⟩
  rintro (_|k) l
  · exact v
  exact a.2 k (by omega)

private theorem tail (g : p r=.decX r q) (l : p q=.decY r z) (e : p z=.halt)
    (y : Nat) : atStep p ⟨q,0,y⟩ (2*y+1) := by
  induction y with
  | zero =>
    refine previous (by simp [stopped,l]) ?_
    simp [Reach.First.atStep,iterateSource,step,stopped,l,e]
  | succ y ih =>
    rw [show 2*(y+1)+1=2*y+1+1+1 by omega]
    refine previous (by simp [stopped,l]) ?_
    simp only [step,l,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    refine previous (by simp [stopped,g]) ?_
    simpa [step,g] using ih

theorem long (g : p r=.decX r q) (l : p q=.decY r z) (e : p z=.halt)
    (x y : Nat) : atStep p ⟨r,x,y⟩ (x+2*y+2) := by
  induction x with
  | zero =>
    rw [Nat.zero_add]
    refine previous (by simp [stopped,g]) ?_
    simpa [step,g] using tail g l e y
  | succ x ih =>
    rw [show x+1+2*y+2=x+2*y+2+1 by omega]
    refine previous (by simp [stopped,g]) ?_
    simpa [step,g] using ih

theorem boost (g : p r=.incX q) (l : p q=.decX q z) (e : p z=.halt) (x : Nat) :
    atStep p ⟨r,x,0⟩ (x+3) := by
  have t (i : Nat) : atStep p ⟨q,i,0⟩ (i+1) := by
    induction i with
    | zero =>
      refine previous (by simp [stopped,l]) ?_
      simp [Reach.First.atStep,iterateSource,step,stopped,l,e]
    | succ i ih =>
      refine previous (by simp [stopped,l]) ?_
      simpa [step,l] using ih
  refine previous (by simp [stopped,g]) ?_
  simpa [step,g] using t (x+1)

theorem sharp (r : Label 2) (b k : Nat) (u : 0<b) :
    complete r b k ↔ max (3*b) (b+3)≤k := by
  constructor
  · intro a
    let q : Label 2 := r+1
    let z : Label 2 := r+2
    have g : q≠r ∧ z≠r ∧ z≠q :=
      (by decide : ∀ v : Fin 3, v+1≠v ∧ v+2≠v ∧ v+2≠v+1) r
    let p : Table 2 := fun i => if i=r then .decX r q else if i=q then .decY r z else .halt
    let w : Table 2 := fun i => if i=r then .incX q else if i=q then .decX q z else .halt
    have l := long (p:=p) (r:=r) (q:=q) (z:=z) (by simp [p]) (by simp [p,g.1])
      (by simp [p,g.2.1,g.2.2]) (b-1) (b-1)
    have h := boost (p:=w) (r:=r) (q:=q) (z:=z) (by simp [w]) (by simp [w,g.1])
      (by simp [w,g.2.1,g.2.2]) (b-1)
    have la := a p ⟨r,b-1,b-1⟩ rfl (by simp [covers];omega) _ l
    have ha := a w ⟨r,b-1,0⟩ rfl (by simp [covers];omega) _ h
    omega
  intro l p s f c h a
  exact Nat.lt_of_lt_of_le (cutoff r b p s f c h a) l

end Rule30.Two.Column.Path.Route
