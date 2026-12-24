import Rule30.CouplerStripeBankWindowPins

/-! Sharp timing of a conditional loss of information on ray 118. With a high lower input, opposite data remain opposite there forever. With a low lower input they agree forever from tick 45. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Strip.Head.Train.Compare.Order.Bridge.Bank (get seed span phase)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record empty)

variable {x : Row} {t : Nat} {q r : Bool}

theorem at44 (q r : Bool) :
    ray (pins q r) 44 117=(!q) ∧
    ray (pins q r) 44 118=(r ^^ !q) := by
  have g : ∀a b : Bool,
    (Packet.evolve (bits a b) 44).testBit 28=(!a) ∧
    (Packet.evolve (bits a b) 44).testBit 29=(b ^^ !a) := by decide +kernel
  have f := (word q r).after 44 (by decide : 31+2*44≤119)
  exact ⟨(f 28 (by decide)).symm.trans (g q r).1,(f 29 (by decide)).symm.trans (g q r).2⟩

theorem at45 (q r : Bool) : ray (pins q r) 45 118=(q && !r) := by
  have g : ∀a b : Bool,
    (Packet.evolve (bits a b) 45).testBit 27=(a && !b) := by decide +kernel
  have f := (word q r).after 45 (by decide : 29+2*45≤119)
  exact (f 27 (by decide)).symm.trans (g q r)

theorem below (q : Bool) : Agree 117 (pins q false) (pins q true) := by
  intro i l
  simp only [pins,if_neg (by omega : i≠118)]

theorem erased (u : Nat) :
    Agree 118 (ray (pins false false) (45+u)) (ray (pins false true) (45+u)) := by
  have f : Agree 118 (ray (pins false false) 45) (ray (pins false true) 45) := by
    intro j l
    by_cases e : j=118
    · rw [e,at45,at45];rfl
    exact (below false).after 45 j (by omega)
  rw [Carrier.add,Carrier.add]
  exact f.after u

theorem retained (u : Nat) :
    ray (pins true false) u 118≠ray (pins true true) u 118 := by
  have g := Bridge.Bank.persist (show installed (pins true false) 0 1 (slot empty 0 true) false
    from selected false) (selected true) u
  rw [Bridge.Bank.get,Bridge.Bank.get,Bridge.Bank.Shield.secondRank,show (↑(118:Nat):Int)=118 by decide,Nat.zero_add] at g
  intro e
  rw [e,Bool.xor_self] at g
  contradiction

theorem precise (q : Bool) (u : Nat) :
    ray (pins q false) u 118≠ray (pins q true) u 118 ↔ u≤44 ∨ q=true := by
  cases q with
  | true => exact ⟨fun _ => Or.inr rfl,fun _ => retained u⟩
  | false =>
    constructor
    · intro e
      by_cases d : u≤44
      · exact Or.inl d
      have v := erased (u-45) 118 (by decide)
      rw [Nat.add_sub_of_le (by omega)] at v
      exact False.elim (e v)
    intro l eq
    have b : Agree 118 (ray (pins false false) u) (ray (pins false true) u) := by
      intro j p
      by_cases e : j=118
      · rwa [e]
      exact (below false).after u j (by omega)
    have z := b.after (44-u) 118 (by decide)
    rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le (by simp at l;omega),
      (at44 _ _).2,(at44 _ _).2] at z
    contradiction

end Rule30.WriteChain.Bank.Window
