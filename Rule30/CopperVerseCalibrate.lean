import Rule30.CopperVerseSweep

/-! Calibrate one raw rank for any two unequal short inputs. Bisection uses the reference clock with the smaller starting age and their numeric difference. No source simulation enters the calibration. -/
namespace Rule30.Copper.Verse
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

open Unison (bisect)

def polarity (q : Socket) (u : Word) (b : Bool) (t : Nat) := Unison.measure q u t ^^ b
def settle (q : Socket) (u : Word) (b : Bool) (t : Nat) :=
  if polarity q u b t then t+2^(q.command+1) else t
def levels (k d : Nat) := k+1-Gray.index (d-1)
def appointment (q : Socket) (u : Word) (b : Bool) (d t : Nat) :=
  bisect (polarity q u b) d (levels q.command d) (settle q u b t)

theorem reversal (q : Socket) (u : Word) (b : Bool) (z m : Nat) :
    polarity q u b (z+2^(q.command+1)*(2*m+1))= !polarity q u b z := by
  unfold polarity Unison.measure
  rw [←Nat.add_assoc,Socket.ray,q.clock.stride,decide_eq_true (by omega)]
  exact (show ∀x y : Bool, (x ^^ true ^^ y)= !(x ^^ y) by decide) _ _

theorem multiple (k d : Nat) (p : 0<d) (h : d≤2^(k+1)) :
    ∃m,d*2^levels k d=2^(k+1)*(2*m+1) := by
  obtain ⟨m,e⟩ := Gray.boundary (d-1)
  have w : 2^Gray.index (d-1)*(2*m+1)=d := by rw [←e,Nat.sub_add_cancel p]
  have s : Gray.index (d-1)≤k+1 := by
    have f : 2^Gray.index (d-1)≤d := by
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (2*m))) (Nat.le_of_eq w)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:Nat))).mp (Nat.le_trans f h)
  refine ⟨m,?_⟩
  calc
    _ = 2^levels k d*(2^Gray.index (d-1)*(2*m+1)) := by rw [w,Nat.mul_comm]
    _ = _ := by rw [←Nat.mul_assoc,←Nat.pow_add,levels,Nat.sub_add_cancel s]

theorem calibration (q : Socket) (u v : Word) (b : Bool) (d t : Nat) (p : 0<d)
    (h : d≤2^(q.command+1)) (a : age 0 v=age 0 u+d) :
    let x := appointment q u b d t
    t≤x ∧ Unison.measure q u x=b ∧ Unison.measure q v x= !b := by
  let y := settle q u b t
  have l : t≤y := by unfold y settle;split <;> omega
  have z : polarity q u b y=false := by
    unfold y settle
    split
    · rename_i g
      have j := reversal q u b t 0
      rw [Nat.mul_one,g] at j
      exact j
    exact Bool.eq_false_iff.mpr (by assumption)
  obtain ⟨m,w⟩ := multiple _ _ p h
  have r : polarity q u b (y+d*2^levels q.command d)=true := by
    rw [w,reversal,z];rfl
  obtain ⟨f,_,i,j⟩ := Unison.splitRise _ _ _ _ z r
  let x := appointment q u b d t
  have shift : Unison.measure q v x=Unison.measure q u (x+d) := by
    rw [Unison.measure,Unison.measure,Socket.entry,Socket.entry,a,
      show q.bias+(age 0 u+d)+x=q.bias+age 0 u+(x+d) by omega]
  refine ⟨Nat.le_trans l f,(show ∀x y : Bool,(x ^^ y)=false → x=y by decide) _ _ i,shift.trans ?_⟩
  exact (show ∀x y : Bool,(x ^^ y)=true → x= !y by decide) _ _ j

end Rule30.Copper.Verse
