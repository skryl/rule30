import Rule30.CopperGuardPostBarrier
import Rule30.PentaChorusDates
/-! Replacing the translated Chorus gate by the current Post
terminal strip would require a nonperiodic western supply as well. -/
namespace Rule30.Copper.GuardPost
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 830000

open Penta
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (board)


theorem lateHead (c p : CTS.Program) (w : Word) (n r : Nat) :
    n≤Chorus.tick c p w n r false := by
  rw [Chorus.privateDate]
  have f : 2^(3*n)≤(board c w).P*2^(3*n) := Nat.le_mul_of_pos_left (2^(3*n)) ((board c w).e.positive _)
  have g := Nat.le_mul_of_pos_right ((board c w).P*2^(3*n))
    (show 0<Queue.body (line p w n)+4+8*Chorus.copy c p w n r false by omega)
  have b : 3*n<2^(3*n) := Nat.lt_two_pow_self
  omega

def visit (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat) :=
  Chorus.tick Pulse.source Pulse.source ((Pulse.input p s).take (Pulse.tick j+1))
    (Pulse.tick j) r false

theorem schedule (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat) :
    j≤visit p s j r ∧ Chorus.Slot (Chorus.time j r) (visit p s j r) := by
  refine ⟨Nat.le_trans (Pulse.tick_bound j) (lateHead ..),?_,Chorus.hour ..⟩
  exact Chorus.room Pulse.source Pulse.source ((Pulse.input p s).take (Pulse.tick j+1))
    (Pulse.tick j) r false _ (List.length_take_le ..)

/-- A hypothetical replacement at the identical physical site and tick.
This is only a condition on its western strip. -/
def Substitution (x : Row) (t : Nat) (A : Int) :=
  ∃k : Nat, A=164+↑k ∧ Support x t k

theorem tooFar (a p : Nat) (l : 0<p) :
    ∃K : Nat,∀t≥K,∀A : Int,32*↑t+22≤A →
      ∀x : Row,Exterior x a p → ¬Substitution x t A := by
  obtain ⟨K,g⟩ := limited a p l
  refine ⟨K+5,?_⟩
  rintro t u A f x h ⟨k,d,e⟩
  exact g x h _ _ (by omega) e

theorem noSubstitution (a q : Nat) (l : 0<q) :
    ∃K,∀j≥K,∀(p : Two.CM.Table) (s : Two.CM.State) (r : Nat) (x : Row),Exterior x a q →
      ¬Substitution x (visit p s j r) (Chorus.place (Chorus.time j r) (visit p s j r)) := by
  obtain ⟨K,g⟩ := tooFar a q l
  refine ⟨K,?_⟩
  intro j u p s r x e
  obtain ⟨v,f⟩ := schedule p s j r
  exact g _ (Nat.le_trans u v) _ f.fits.1 x e

end Rule30.Copper.GuardPost
