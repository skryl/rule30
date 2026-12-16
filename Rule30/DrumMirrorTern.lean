import Rule30.DrumMirrorClock
import Rule30.PentaTernIsolation

/-! A two-state active subsystem of Tern. The lamp supplies the next
pin indefinitely and changing only the lamp reverses that next pin.
The packet claim concerns the ordinary orbit. -/
namespace Rule30.DrumMirror.Active
open Penta
open Two.Feedback
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def phase (b : Bool) : Digit := if b then 2 else 4

theorem table : ∀ b : Bool,
    (word b).testBit 2=b ∧
    (∀ i : Fin 8, (word b).testBit (3+i.val)=(Five.packet (phase b)).testBit i.val) ∧
    Cord.beam b (phase b)=(!b) ∧ Five.act b (phase b)=phase (!b) := by decide +kernel

theorem unique_packet : ∀ s v : Digit,
    (∀ i : Fin 8,(Five.packet s).testBit i.val=(Five.packet v).testBit i.val) → s=v :=
  by decide +kernel

theorem pin (b : Bool) (tail : Row) (k : Nat) :
    Tern.pin (row b tail) k=state b k := by
  have h := (every b tail k).first.data 2 (by decide)
  rw [coordinates] at h
  rw [Tern.pin,Tern.frame,show (-1:Int)-18*↑k=0+↑(2:Nat)-3-18*↑k by omega]
  exact h.symm.trans (table _).1

theorem lamp (b : Bool) (tail : Row) (k : Nat) :
    Tern.lamp (row b tail) k=(!state b k) := by
  have h := lit (every b tail k).first
  rw [after] at h
  rw [Tern.lamp,show (-1:Int)-18*↑k=2-3-18*↑k by omega]
  exact h

theorem packet (b : Bool) (tail : Row) (k : Nat) :
    Tern.holds (row b tail) k (phase (state b k)) := by
  intro i l
  have h := (every b tail k).first.data (3+i) (by omega)
  rw [coordinates] at h
  rw [Tern.frame,show (0:Int)+↑i-18*↑k=0+↑(3+i:Nat)-3-18*↑k by omega]
  exact ((table _).2.1 ⟨i,l⟩).symm.trans h

theorem returns (b : Bool) (tail : Row) : Tern.Returns (row b tail) := by
  intro k s g
  have e : s=phase (state b k) := unique_packet _ _ fun i =>
    (g _ i.isLt).trans (packet b tail k _ i.isLt).symm
  rw [e,pin,lamp,(table _).2.2.1,(table _).2.2.2]
  exact ⟨rfl,packet b tail (k+1)⟩

theorem feedback (b : Bool) (tail : Row) (k : Nat) :
    Tern.pin (row b tail) (k+1)=Tern.lamp (row b tail) k := by
  rw [pin,lamp,state]

theorem revised (b : Bool) (tail : Row) (k : Nat) :
    revise (stage b tail k) (state b k)=Rail.shift (Tern.invert (row b tail) k) (3+18*(k:Int)) := by
  funext i
  rw [revise,EdgeTrain.put,Rail.shift]
  by_cases e : i=2
  · subst i
    rw [if_pos rfl,show (2:Int)-(3+18*↑k)= -1-18*↑k by omega,Tern.changed,lamp,Bool.not_not]
  rw [if_neg e,Tern.invert,Recurrent.toggle,if_neg (by omega),after,
    show i-3-18*↑k=i-(3+18*↑k) by omega]

theorem counterfactual (b : Bool) (tail : Row) (k : Nat) :
    run (Tern.invert (row b tail) k) 31 (site (k+1))=(!Tern.pin (row b tail) (k+1)) := by
  have e := causal (every b tail k).first
  rw [revised,Rail.shifted] at e
  rw [pin,state,Bool.not_not,site,show (-1:Int)-18*↑(k+1:Nat)= -16-(3+18*↑k) by omega]
  exact e

theorem unscreened (b : Bool) (tail : Row) (k : Nat) :
    ¬Tern.Screen (row b tail) (3*k+1) ∨ ¬Tern.Screen (row b tail) (3*k+2) := by
  have u : Tern.Revision (row b tail) k (Tern.invert (row b tail) k) := by
    intro j l
    rw [Tern.invert,Recurrent.toggle,if_neg (by omega)]
  have d : run (Tern.invert (row b tail) k) (39*(k+1)-(39*k+8)) (site (k+1))≠
      Tern.pin (row b tail) (k+1) := by
    rw [show 39*(k+1)-(39*k+8)=31 by omega,counterfactual]
    cases Tern.pin (row b tail) (k+1) <;> decide
  obtain ⟨m,a,c,h⟩ := Tern.necessary (by omega : k<k+1) u d
  rcases (by omega : m=3*k+1 ∨ m=3*k+2) with e|e
  · exact Or.inl (e ▸ h)
  exact Or.inr (e ▸ h)

end Rule30.DrumMirror.Active
