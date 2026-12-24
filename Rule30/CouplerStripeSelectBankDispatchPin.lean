import Rule30.CouplerStripeSelectBankDispatchPlay

/-! After setup the two literal pin choices have identical
emission dates and identical earlier commands at every trigger.
The last pair of commands differs by exactly the program output
difference, however long the circuit has run. -/
namespace Rule30.WriteChain.Select.Bank.Dispatch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

attribute [local irreducible] Carrier.ray Cascade.leave Cascade.index delay adjustment
attribute [local irreducible] build atLoad digits

theorem record (xs : List Op) (n : Nat) (v : Word) (z : Bool) (b : 2≤n)
    (u : Nat) (l : interval n≤u) :
    let s := atLoad xs n
    let w := digits xs n v
    let x := build xs n v z
    (∀i,i≤n → Cascade.leave x s (s+u) i=s+delay s u w i) ∧
      (∀i,i<n → Cascade.command x s (s+u) i=label s u w i) ∧
      Cascade.command x s (s+u) n=
        ((Gate.follow xs z ^^ compensate xs n v) ^^ adjustment s u n w) := by
  have h := initial xs n v z
  refine ⟨fun _ a => timing h b l a,fun i a => ?_,?_⟩
  · rw [physical h b l (Nat.le_of_lt a),Strip.Head.Train.Compare.Order.Bridge.Bank.lower h i a]
    rfl
  rw [physical h b l (Nat.le_refl n),h.2.1]

theorem pinDifference (xs : List Op) (n : Nat) (v : Word) (b : 2≤n) (k : Nat) :
    let s := atLoad xs n
    let t := start xs n 0+4*k
    let x := build xs n v false
    let y := build xs n v true
    (∀i,i≤n → Cascade.leave x s t i=Cascade.leave y s t i) ∧
      (∀i,i<n → Cascade.command x s t i=Cascade.command y s t i) ∧
      (Cascade.command x s t n ^^ Cascade.command y s t n)=
        (Gate.follow xs false ^^ Gate.follow xs true) := by
  let s := atLoad xs n
  let u := trigger s n+4*k
  have l : interval n≤u := Nat.le_trans (schedule _ _).1 (Nat.le_add_right _ _)
  obtain ⟨a,c,d⟩ := record xs n v false b u l
  obtain ⟨e,f,g⟩ := record xs n v true b u l
  have r : start xs n 0+4*k=atLoad xs n+u := by
    unfold start u s
    omega
  dsimp only
  rw [r,d,g]
  exact ⟨fun i z => (a i z).trans (e i z).symm,fun i z => (c i z).trans (f i z).symm,
    (show ∀p q r s : Bool,((p ^^ r ^^ s) ^^ (q ^^ r ^^ s))=(p ^^ q) by decide) _ _ _ _⟩

end Rule30.WriteChain.Select.Bank.Dispatch
