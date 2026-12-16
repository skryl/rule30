import Rule30.CopperGuardThreadWriteRoute
import Rule30.CopperGuardThreadPath
/-!
The incoming cell is the selected literal F head carried from
its actual launch. Its polarity at contact is shared across all
slots. A quiet companion has the opposite literal launch bit.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

def lag (s j : Nat) := (rig s).stride*delta s j false

variable (s j : Nat) (h : j≤s)
include h

theorem assigned (b : Bool) :
    ∃ w, (current s j b (rank s)).tape=b::w := by
  cases b
  · rw [trainHead _ _ h]
    exact ⟨_,rfl⟩
  rw [quietHead _ _ h]
  exact ⟨_,rfl⟩

theorem trace (b : Bool) (d : Nat) :
    (rig s).sample (input s j b) (rank s) d=
      ((rig s).reference (rank s) d ^^ (!b)) := by
  obtain ⟨w,e⟩ := assigned s j h b
  exact (rig s).movie _ _ (livePair s j h b (rank s)) (Nat.le_refl _) b w e d

theorem literal (b : Bool) :
    (rig s).sample (input s j b) (rank s) 0=b := by
  have g : (rig s).reference (rank s) 0=true := (rig s).oriented
  rw [trace _ _ h,g];cases b <;> decide

theorem positiveLag : 0<lag s j := Nat.mul_pos (rig s).positive (window s j h false).1

theorem carried :
    (rig s).sample (input s j false) (rank s) (lag s j)=false := by
  have f : (rig s).tick (input s j false) (rig s).K+lag s j=(rig s).socket.tick :=
    offset s j h
  exact ((rig s).contact _ _ f).trans (bit s j h false)

theorem aligned : (rig s).reference (rank s) (lag s j)=true := by
  have f := trace s j h false (lag s j)
  rw [carried _ _ h] at f
  cases e : (rig s).reference (rank s) (lag s j) <;> rw [e] at f <;> first | rfl | contradiction

theorem retained :
    let r := rig s
    let w := input s j false
    let t := r.tick w r.K
    let x := run (r.row w) t
    let u := r.emitter r.K t
    Rightmost (run (Copper.flip x u) (lag s j)) (r.scene w) r.origin :=
  (rig s).retained (input s j false) (lag s j) (offset s j h)

theorem survivor :
    Reads s j false (rank s) (Siren.flag++Siren.render (buffer (s+1))) ∧
    tick s j false (rank s)<T s ∧ T s<tick s j false (rank s+1) ∧
    (rig s).sample (input s j false) (rank s) 0=false ∧
    (rig s).sample (input s j false) (rank s) (lag s j)=false ∧
    Watched.Control.First (row s j false) (rig s).due ∧
    ∀ t, ¬Watched.alarm.fires (edited s j false t) ∧
      ¬Watched.alarm.fires (run (row s j true) t) := by
  refine ⟨?_,(during s j h).1,(during s j h).2.2,literal s j h false,
    carried s j h,report s j h,fun t => ⟨veto s j h t,quietForever s j h t⟩⟩
  rw [←train,←trainHead _ j h]
  exact (advance s j h false _).2.1

end Rule30.Copper.GuardThread
