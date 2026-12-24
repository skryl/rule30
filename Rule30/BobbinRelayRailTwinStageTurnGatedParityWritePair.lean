import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteBarren

/-!
Both possible sites are ordinary one-tick XOR writes. No other differing cell enters that local update.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def field (x : Row) (a q : Nat) : Field :=
  fun r i => layer x (a+r) (q-1+i)

/-- The control bits differ. The targets agree at first and differ a tick
later. On each orbit the target is XORed with that orbit's own control bit. -/
def Diverge (x y : Row) (a b q j : Nat) :=
  layer x a q≠layer y b q ∧ layer x a j=layer y b j ∧
  layer x (a+1) j=(layer x a j ^^ layer x a q) ∧
  layer y (b+1) j=(layer y b j ^^ layer y b q) ∧
  layer x (a+1) j≠layer y (b+1) j

def Choice (x y : Row) (a b q : Nat) :=
  (Diverge x y a b q (q+1) ∧ layer x a (q-1)=false ∧ layer y b (q-1)=false) ∨
  (Diverge x y a b q (q+2) ∧ layer x a (q+1)=false ∧ layer y b (q+1)=false)

variable {x y : Row} {a b q : Nat}

theorem regular (x : Row) (a q : Nat) : Regular (field x a q) := by
  intro r i
  rw [field,field,field,field,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
  exact update x _ _

theorem lower (l : 1≤q) :
    layer x (a+1) (q+1)=
      (layer x a (q+1) ^^ (layer x a q || layer x a (q-1))) := by
  have h := update x a (q-1)
  rw [show q-1+2=q+1 by omega,Nat.sub_add_cancel l] at h
  exact h

theorem firstWrite (l : 1≤q) (d : layer x a q≠layer y b q)
    (e : layer x a (q-1)=layer y b (q-1))
    (u : layer x a (q+1)=layer y b (q+1))
    (w : layer x (a+1) (q+1)≠layer y (b+1) (q+1)) : Choice x y a b q := by
  have f : layer y b (q-1)=false := by
    cases v : layer y b (q-1) with
    | false => rfl
    | true =>
      rw [lower l,lower (x:=y) l,u,e,v,Bool.or_true,Bool.or_true] at w
      exact False.elim (w rfl)
  refine Or.inl ⟨⟨d,u,?_,?_,w⟩,e.trans f,f⟩
  · rw [lower l,e,f,Bool.or_false]
  rw [lower l,f,Bool.or_false]

theorem secondWrite (d : layer x a q≠layer y b q)
    (e : layer x a (q+1)=layer y b (q+1))
    (u : layer x a (q+2)=layer y b (q+2))
    (w : layer x (a+1) (q+2)≠layer y (b+1) (q+2)) : Choice x y a b q := by
  have f : layer y b (q+1)=false := by
    cases v : layer y b (q+1) with
    | false => rfl
    | true =>
      rw [update,update,u,e,v,Bool.true_or,Bool.true_or] at w
      exact False.elim (w rfl)
  refine Or.inr ⟨⟨d,u,?_,?_,w⟩,e.trans f,f⟩
  · rw [update,e,f,Bool.false_or]
  rw [update,f,Bool.false_or]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
