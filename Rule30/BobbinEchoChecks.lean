import Rule30.BobbinEchoInitial

/-! Four independently altered trajectories, with exact readouts at every subsequent milestone. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def edited (j : Fin 6) := code j ^^^ 2^index j
def affected (j k : Fin 6) := decide (j.val≠1 ∨ k.val≠2)
def Reads (j : Fin 6) (p : Nat) :=
  Valid (edited j) p ∧ ∀ k : Fin 6,j.val<k.val →
    sample (edited j) p (date k-date j) (index k)=(raw k ^^ affected j k)

instance (j : Fin 6) (p : Nat) : Decidable (Reads j p) := by unfold Reads;infer_instance

theorem birth4 : Reads 0 19 := by decide +kernel
theorem birth11 : Reads 1 23 := by decide +kernel
theorem return4 : Reads 2 22 := by decide +kernel
theorem return11 : Reads 3 24 := by decide +kernel

theorem charts (j : Fin 6) (l : j.val<4) : ∃ p,Reads j p := by
  have z : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
    have : ∀ k : Fin 6,k.val<4 → k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
    exact this j l
  rcases z with rfl|rfl|rfl|rfl
  · exact ⟨_,birth4⟩
  · exact ⟨_,birth11⟩
  · exact ⟨_,return4⟩
  exact ⟨_,return11⟩

theorem displayed (j k : Fin 6) (u : j.val<4) (l : j.val<k.val) :
    (walk (edited j) (date k-date j)).testBit (index k)=(raw k ^^ affected j k) := by
  obtain ⟨p,h⟩ := charts j u
  exact (evaluate h.1 _ _ (width _)).trans (h.2 k l)

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
