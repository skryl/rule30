import Rule30.CopperOboePrefix

/-! Calibration uses both possible input ages and is shared by both orders. It never evaluates a step of the supplied computation. -/
namespace Rule30.Copper.Oboe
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
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

namespace Job
variable (z : Job)

def number (v : Bool) := age 0 (z.tape v)
def host (t : Nat) : Socket := ⟨Verse.machine,z.chosen,t,0⟩
def early := decide (z.number true<z.number false)
def difference := z.number (!z.early)-z.number z.early
def tune (t : Nat) :=
  Verse.appointment (z.host 0) (z.tape z.early) z.early z.difference t
def cap (j : Nat) := max (z.number false).log2 (z.number true).log2+j*((z.host 0).width-1)
def reserve := 2^(z.chosen+(z.cap z.chosen+3))
def rig := z.host (z.tune z.reserve)
def row (v : Bool) := Chant.board z.rig (z.tape v)

theorem small (v : Bool) : z.number v≤2^z.chosen := by
  rw [number,age,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt (Verse.bound _ (Nat.le_refl _)))
    (Nat.pow_le_pow_right (by decide) (z.past v))

theorem strict : z.number z.early<z.number (!z.early) := by
  have g : z.number false≠z.number true := by
    intro e
    apply z.distinct
    simp only [number,age,Nat.pow_zero,Nat.one_mul] at e
    exact Queue.Binary.injective _ _ (by omega)
  unfold early
  by_cases p : z.number true<z.number false
  · rw [decide_eq_true p];exact p
  rw [decide_eq_false p,Bool.not_false];omega

theorem sameClock (m : Nat) (u : Word) :
    Unison.measure (z.host m) u=Unison.measure (z.host 0) u := by
  funext k
  unfold Unison.measure Socket.entry Socket.ray Socket.bias
  rw [show (z.host m).clock=(z.host 0).clock from rfl,
    show (z.host m).command=(z.host 0).command from rfl]

theorem setting (t : Nat) (v : Bool) :
    t≤z.tune t ∧ Unison.measure (z.host 0) (z.tape v) (z.tune t)=v := by
  have p := z.strict
  have l : z.difference≤2^((z.host 0).command+1) := by
    have e := z.small (!z.early)
    change _≤2^(z.chosen+1)
    rw [Nat.pow_succ];unfold difference;omega
  obtain ⟨g,x,y⟩ := Verse.calibration (z.host 0) (z.tape z.early) (z.tape (!z.early))
    z.early z.difference t (by unfold difference;omega) l
    (Nat.add_sub_of_le (Nat.le_of_lt p)).symm
  refine ⟨g,?_⟩
  by_cases u : v=z.early
  · rw [u];exact x
  rw [Bool.eq_not_of_ne u]
  exact y

theorem contact (v : Bool) : run (z.row v) z.rig.tick (Chant.port z.rig)=v := by
  rw [row,Unison.readPort,rig,z.sameClock]
  exact (z.setting _ v).2

theorem installed (v : Bool) : (Chant.encoding z.rig).row (z.tape v)=z.row v :=
  Chant.installed _ _

end Job

end Rule30.Copper.Oboe
