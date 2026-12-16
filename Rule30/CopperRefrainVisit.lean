import Rule30.CopperRefrainReturns

/-! A rooted moving interpretation using only the physical band, loaded clock and fixed table shape. The stationary listener does not follow this relation. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Forte (rig)
open Track.Latch.Script renaming program → table

variable (x y : Nat)

def scene (t : Nat) : Row :=
  fun i => frame (Forte.row x y) t (i-Chant.base (rig x y))

/-- Record only transitions from the true initial row. -/
inductive Visit : Nat → Nat → Prop where
  | start : Visit 0 0
  | step {j t d} : Visit j t → Step (channel x y) (shape table) (scene x y t) d →
      Visit (j+1) (t+(rig x y).period*d)

theorem present (j : Nat) : Visit x y j (launch x y j) := by
  induction j with
  | zero => rw [starts];exact .start
  | succ j ih =>
    obtain ⟨_,d,_,h,e⟩ := execution x y j
    rw [←e]
    exact .step ih ((h d).mpr rfl)

theorem exact {j t : Nat} : Visit x y j t ↔ t=launch x y j := by
  constructor
  · intro v
    induction v with
    | start => exact (starts _ _).symm
    | @step j t d v a ih =>
      obtain ⟨_,w,_,h,e⟩ := execution x y j
      rw [ih] at a
      rw [ih,(h d).mp a]
      exact e
  intro h
  rw [h]
  exact present x y j

def rise (j : Nat) :=
  ∃t,Visit x y j t ∧ scene x y t ((channel x y).tap (j+1))=true

theorem seen (j : Nat) : rise x y j ↔ sensor x y j=true := by
  constructor
  · rintro ⟨t,h,g⟩
    rw [(exact x y).mp h] at g
    exact g
  intro h
  exact ⟨_,present x y j,h⟩

theorem changed (j : Nat) (v : Word) :
    let c := channel x y
    let z := Copper.flip (physical x y j) (c.tap (j+1))
    accepts c (rig x y).width z j (sensor x y j::v)=false := by
  dsimp only
  apply veto
  rw [Copper.flip,if_pos rfl,full]
  cases sensor x y j <;> decide

end Rule30.Copper.Refrain
