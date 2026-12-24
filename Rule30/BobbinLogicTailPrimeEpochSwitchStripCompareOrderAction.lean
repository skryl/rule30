import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLocator

/-! A passing gate reuses the differing bit as a right operand.
A high middle operand erases the difference at that output. Both
rows here are times of the same autonomous orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
open Carrier (ray Agree)
variable {x : Row} {q : Bool} {p : Nat}

theorem later (x : Row) (p t : Nat) (i : Int) :
    ray (view x p) t i=ray x (5*p+t) (2*↑p+i) := by
  rw [view,translate,←Carrier.add,shift]

theorem monotone (h : valid x [] q) (pos : 0<p) (t : Nat) :
    edge x p t≤edge x p (t+1) := by
  have a := front h pos t
  have b := front h pos (t+1)
  apply Int.le_of_not_gt
  intro g
  apply b.different
  rw [Carrier.advance,Carrier.advance,a.prior _ (by omega),a.prior _ (by omega),
    a.prior _ g]

theorem holds (h : valid x [] q) (pos : 0<p) (t : Nat) :
    edge x p t=edge x p (t+1) ↔ ray x t (edge x p t-1)=false := by
  let i := edge x p t
  have a := front h pos t
  have b := front h pos (t+1)
  have f : (ray x (t+1) i≠ray (view x p) (t+1) i) ↔ ray x t (i-1)=false := by
    rw [Carrier.advance,Carrier.advance,←a.prior (i-2) (by unfold i;omega),
      ←a.prior (i-1) (by unfold i;omega)]
    have z : ray x t i≠ray (view x p) t i := a.different
    cases e : ray x t (i-1) <;> simp [localRule,z]
  constructor
  · intro e
    apply f.mp
    unfold i
    rw [e]
    exact b.different
  intro e
  have m := monotone h pos t
  exact Int.le_antisymm m (Int.le_of_not_gt (fun g => f.mpr e (b.prior i g)))

def firing (x : Row) (p t : Nat) (i : Int) :=
  let a := ray x t
  let b := ray x (5*p+t)
  let j := 2*(p:Int)+i
  (∀k : Int,k<i → a k=b (2*↑p+k)) ∧ a i≠b j ∧ a (i-1)=false ∧
  ray x (t+1) i=(a (i-2) ^^ a i) ∧
  ray x (5*p+(t+1)) j=(a (i-2) ^^ b j) ∧
  ray x (t+1) i≠ray x (5*p+(t+1)) j

theorem fire (h : valid x [] q) (pos : 0<p) {t : Nat}
    (e : edge x p t=edge x p (t+1)) : firing x p t (edge x p t) := by
  let i := edge x p t
  have a := front h pos t
  have u : ray x (t+1) i≠ray (view x p) (t+1) i := by
    unfold i
    rw [e]
    exact (front h pos _).different
  have g : ray x t (i-1)=false := (holds h pos t).mp e
  refine ⟨fun k l => (a.prior k l).trans (later _ _ _ _),?_,g,?_,?_,?_⟩
  · rw [←later]
    exact a.different
  · rw [Carrier.advance,g,localRule,Bool.false_or]
  · rw [←later,←later,Carrier.advance,←a.prior _ (by omega),←a.prior _ (by omega),g,
      localRule,Bool.false_or]
  rw [←later]
  exact u

theorem blocked (h : valid x [] q) (pos : 0<p) {t : Nat}
    (e : edge x p t<edge x p (t+1)) :
    let i := edge x p t
    let j := 2*(p:Int)+i
    ray x t (i-1)=true ∧ ray x t i≠ray x (5*p+t) j ∧
    ray x (t+1) i=ray x (5*p+(t+1)) j := by
  dsimp only
  rw [←later,←later]
  exact ⟨(show ∀b : Bool,b≠false → b=true by decide) _ (fun a => (Int.ne_of_lt e) ((holds h pos t).mpr a)),
    (front h pos t).different,(front h pos _).prior _ e⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
