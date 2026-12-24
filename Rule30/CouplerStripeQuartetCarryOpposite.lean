import Rule30.CouplerStripeQuartetCarryBound
import Rule30.CouplerStripeQuartetResult

/-! Opposite incoming streams force the neighboring stored
answers to agree and disagree repeatedly, regardless of their
starting values and of all cells between the tap and the target. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

theorem emits (a b c d e q : Bool) :
    emit (pack a b c d e) q=Weft.gate (d,e) q := by decide +revert +kernel

theorem produced (x : Row) (k : Int) (t : Nat) :
    target x k (t+1)=emit (cells x k t) (target x k t) := by
  rw [applyWord,cells,emits]
  rfl

variable {x y : Row} {s t P R : Nat} {k l : Int}

theorem Source.switches (h : Source x s k P) (g : Source y t l R)
    (e : ∀i,ray y (t+i) l=(!ray x (s+i) k)) (v : Bool) :
    ∃i,0<i ∧ i≤(if v then 14 else 10) ∧
      (target x k (s+i) ^^ target y l (t+i))≠v := by
  let f := fun i : Nat => (cells x k (s+i+1),cells y l (t+i+1))
  let a := fun i : Nat => target x k (s+i+1)
  let b := fun i : Nat => target y l (t+i+1)
  have q : Playing f a b := by
    constructor
    · intro i
      refine ⟨ray x (s+i) k,?_⟩
      unfold f
      rw [←Nat.add_assoc s i,←Nat.add_assoc t i,h.moves (by omega),g.moves (by omega),e]
      rfl
    · intro i
      unfold a
      rw [produced,←Nat.add_assoc s i]
    intro i
    unfold b
    rw [produced,←Nat.add_assoc t i]
  obtain ⟨i,u,r⟩ := q.switch v
  refine ⟨i+1,by omega,by cases v <;> simp at u ⊢ <;> omega,?_⟩
  rw [←Nat.add_assoc s i,←Nat.add_assoc t i]
  exact r

theorem Source.targetPeriod (h : Source x s k P) (z : P%6=2 ∨ P%6=4)
    (a : s+8*(2*P+20)≤t) : target x k (t+2*P)=target x k t := by
  have e (u : Nat) : ray x (s+u) k=ray x (s+2*P+u) k := by
    rw [show s+2*P+u=s+u+P+P by omega,h.flips _ (by omega),h.flips _ (by omega),
      Bool.not_not]
  have g := h.sync (h.later (t:=s+2*P) (by omega)) z e 8 (by decide)
    (t-s) (by omega)
  rw [show s+2*P+(t-s)=t+2*P by omega,show s+(t-s)=t by omega] at g
  exact g.symm

end Rule30.WriteChain.Quartet
