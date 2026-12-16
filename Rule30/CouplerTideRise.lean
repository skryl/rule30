import Rule30.CouplerCorridorChain
import Rule30.CouplerTideResult

/-! Tide keeps every live entrance neutral through D steps.
The true first exhaustion precedes every first opening along
every Rise path on the signaling orbit. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

open Resend.Rise
open Rule30.Coupler.Corridor

variable (n : Nat) (empty b : Bool)

theorem clear : Clear (board n empty b) (date n empty) := by
  apply Clear.initial
  intro i l
  have h := covered n empty b 0 (Nat.zero_le _) i (by unfold front;omega)
  change board n empty b i=_ at h
  rw [h]
  apply Flare.same
  unfold front
  omega

theorem done : atTick n true (finish n)<29*date n empty := by
  have f := finiteTimes n
  have p := Nat.two_pow_pos (high n)
  rw [←actual,atTick,atTick]
  cases empty
  · rw [show rank n false=last n from rfl]
    omega
  rw [show rank n true=finish n from rfl]
  omega

theorem afterEmpty {k t : Nat} (c : Chain (board n empty true) 0 k t)
    (g : ¬Neutral (run (board n empty true) t) (0+k)) :
    date n empty<k ∧ atTick n true (finish n)<t :=
  let u := (clear n empty true).late c g
  ⟨u.1,Nat.lt_trans (done n empty) u.2⟩

theorem path : Resend.Rise.Route (board n empty b) 0 ↔ ends n b := by
  rw [←Resend.Rise.route (clear n empty b).start,pair]

theorem exits :
    ∃ k t,date n empty<k ∧ atTick n true (finish n)<t ∧
      Chain (board n empty true) 0 k t ∧ ∃ j≤6,
      Resend.opened (run (board n empty true) t) (site (0+k)) j ∧
      ∃ i≥j,Resend.data (run (board n empty true) t) (site (0+k)) i := by
  obtain ⟨k,t,l,h,g,o⟩ := (clear n empty true).route.mp
    ((pair n empty true).mpr ((choice n true).mpr rfl))
  exact ⟨k,t,l,Nat.lt_trans (done n empty) h,g,o⟩

end Rule30.Coupler.Tide
