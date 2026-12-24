import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankOutput

/-!
The original conditional switch still fires and repairs locally. The additional western gate prevents identifying this switch with the outermost defect.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Return (x : Row) (t : Nat) (z : Int) (d : Nat) :=
  (∀r<d,Head.report (Head.face (Rule30.run x (t+r)) z)=false) ∧
  Head.report (Head.face (Rule30.run x (t+d)) z)=true ∧
  (∀k<4,Head.face (Rule30.run x (t+d+2)) z k=false) ∧
  Head.face (Rule30.run x (t+d+4)) z 0=false ∧
  Head.face (Rule30.run x (t+d+4)) z 1=true

variable {x y : Row} {z : Int} {t d N i j : Nat} {c : Bool}

theorem returnOf (e : z%2=1) (r : Head.Fire x t z d) :
    Return x t z d := by
  obtain ⟨f,g,h⟩ := r
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i l
    have p := f i l
    exact Bool.eq_false_iff.mpr (fun v => p.2 ((Head.detect p.1.2.1 e).mp v))
  · exact (Head.detect (fun i l => g.1.1 i (by omega) : Calm (Rule30.run x (t+d)) z)
      e).mpr g.1
  · intro k l
    unfold Head.face
    obtain ⟨w,a,b,q⟩ := h.1
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero,w _ (by omega),e];rfl
    · exact a
    · rw [show z+↑(2:Nat)=z+1+1 by omega];exact b
    rw [show z+↑(3:Nat)=z+1+2 by omega];exact q
  · rw [Head.face,Int.natCast_zero,Int.add_zero,show t+d+4=t+d+2+2 by omega,
      h.2.2.1 z (by omega),e]
    rfl
  exact h.2.2.2.1

theorem sameReturn (h : Return x t z d) (g : d≤5)
    (w : ∀r≤14,Head.face (Rule30.run y (t+r)) z=Head.face (Rule30.run x (t+r)) z) :
    Return y t z d := by
  refine ⟨fun r l => ?_,?_,?_,?_,?_⟩
  · rw [w _ (by omega)]
    exact h.1 r l
  · rw [w _ (by omega)]
    exact h.2.1
  · rw [Nat.add_assoc,w _ (by omega),←Nat.add_assoc]
    exact h.2.2.1
  · rw [Nat.add_assoc,w _ (by omega),←Nat.add_assoc]
    exact h.2.2.2.1
  rw [Nat.add_assoc,w _ (by omega),←Nat.add_assoc]
  exact h.2.2.2.2

theorem repaired (a : i≤N) (b : j≤N) (c : Bool) :
    let r := pulses N i j
    let x := initial N i j c
    let t := endAt r
    Return x t (cursor x t) (Head.waitTicks (odd r) c) := by
  have l := Nat.le_refl (endAt (pulses N i j))
  have w := same (copies a b c) l
  have h := Head.registers a b c
  have g := returnOf h.2.1.1.1 h.2.2.2.2.2.2
  dsimp only
  rw [w]
  apply sameReturn g
  · unfold Head.waitTicks
    split
    · decide
    split <;> decide
  intro r k
  exact funext (window a b c l r k)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
