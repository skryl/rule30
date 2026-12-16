import Rule30.CouplerFluteReport

/-! Single-cell diagnostics at any round. The active and suppressed
outcomes both recover the entire western clock and output port. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def change (x : Row) (a : Int) (k : Nat) (u : Bool) : Row := fun i =>
  if i=a+1 then u else run x (16*k) i

theorem edited (x : Row) (a : Int) (k : Nat) (u : Bool) :
    change x a k u (a+1)=u ∧ ∀i,i≠a+1 → change x a k u i=run x (16*k) i :=
  ⟨by simp [change],fun i d => by rw [change,if_neg d]⟩

theorem kept (h : Ready x a) (k : Nat) (u : Bool) : Ready (change x a k u) a := by
  intro i l
  rw [(edited ..).2 i (by omega),ready h k _ l]

theorem selectReport (h : Ready x a) (k : Nat) (u : Bool) :
    (Report (change x a k u) a 12 ↔ u=true) ∧
    (∀s<12,¬Report (change x a k u) a s) ∧
    (∀n,Ready (run (change x a k u) (16*n)) a) := by
  have q := kept h k u
  refine ⟨?_,?_,ready q⟩
  · rw [show 12=16*0+12 by rfl,sampled q,Call]
    simp [run,change]
  intro s d e
  obtain ⟨j,_,l⟩ := (exactTime q).mp e
  omega

theorem flip (h : Ready x a) (k : Nat) :
    let z := change x a k (!(run x (16*k) (a+1)))
    z (a+1)≠run x (16*k) (a+1) ∧
      (Report z a 12 ↔ ¬Report x a (16*k+12)) ∧ ∀n,Ready (run z (16*n)) a := by
  dsimp only
  obtain ⟨r,_,p⟩ := selectReport h k (!(run x (16*k) (a+1)))
  refine ⟨?_,?_,p⟩
  · rw [(edited ..).1]
    cases run x (16*k) (a+1) <;> decide
  rw [r,sampled h,Call]
  cases run x (16*k) (a+1) <;> decide

end Rule30.Coupler.Flute
