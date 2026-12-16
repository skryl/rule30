import Rule30.CopperRefrainRead

/-! Every command of the eight-phase compilation has a literal head on the same installed row from tick zero, including every future terminal triple. -/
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

open Track.Mirror (tape)
open Forte (rig)

def launch (x y : Nat) := date (rig x y) (tape x y)
def channel (x y : Nat) := Chant.reader (rig x y) (tape x y)
def physical (x y j : Nat) : Row :=
  fun i => frame (Forte.row x y) (launch x y j) (i-Chant.base (rig x y))
def sensor (x y j : Nat) :=
  run (Forte.row x y) (launch x y j) (site (rig x y) (tape x y) j)

variable (x y : Nat)

theorem launchHead (j : Nat) :
    (iterateSource CTS.next (Scale.initial x y) j).tape.head?=some (sensor x y j) := by
  rw [sensor,Forte.board]
  exact head _ _ j (Forte.liveAll x y _)

theorem high (j : Nat) : High (Scale.initial x y) j ↔ sensor x y j=true := by
  rw [High,launchHead,Option.some.injEq]

theorem triple (j : Nat) : Triple (Scale.initial x y) j ↔
    sensor x y j=true ∧ sensor x y (j+10)=true ∧ sensor x y (j+20)=true := by
  rw [Triple,high,high,high]

theorem earlier {j : Nat} (g : j≤(rig x y).command) :
    launch x y j=Bellows.time x y j :=
  fixed _ _ g (Forte.liveAll x y _)

theorem starts : launch x y 0=0 := by
  rw [earlier x y (Nat.zero_le _),Bellows.time,Socket.time,Socket.strobe,Queue.Binary.elapsed]
  change (rig x y).period*(age 0 (tape x y)-age 0 (tape x y))=0
  rw [Nat.sub_self,Nat.mul_zero]

theorem rawHead : sensor x y (rig x y).command=Scale.bit x y :=
  Option.some.inj ((launchHead x y _).symm.trans (Forte.joint x y).1.head)

theorem execution (j : Nat) :
    let c := channel x y
    let z := physical x y j
    (∀i v,accepts c (rig x y).width z i v=true ↔
      j=i ∧ v=(iterateSource CTS.next (Scale.initial x y) j).tape) ∧
      ∃d,0<d ∧ (∀w,Step c (shape Track.Latch.Script.program) z w ↔ w=d) ∧
        launch x y j+(rig x y).period*d=launch x y (j+1) := by
  unfold physical
  rw [Forte.board]
  exact actual _ _ j (Forte.liveAll x y _)

theorem full (j : Nat) :
    (physical x y j) ((channel x y).tap (j+1))=sensor x y j := rfl

theorem strict (j : Nat) : launch x y j<launch x y (j+1) := by
  obtain ⟨_,d,h,_,e⟩ := execution x y j
  rw [←e]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Unison.bright (rig x y)) h)

theorem grows {i j : Nat} (e : i≤j) : launch x y i≤launch x y j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le e with h|h
    · rw [h];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (strict x y j))

theorem base (j : Nat) : Bellows.time x y j≤launch x y j := by
  rw [launch,elapsed]
  exact Nat.le_add_right _ _

end Rule30.Copper.Refrain
