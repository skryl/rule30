import Rule30.FlarePinRead
import Rule30.FlareBeamDock

/-! Prepare a nine-bit receiver on the west while preserving all
source rays at and east of the sampled cell, at every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a : Int} {b : Bool} {t u n m k : Nat}

open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track

def template (a i : Int) :=
  if i<a-9 then bit (83+(i-(a-9))) else (246:Nat).testBit (i-(a-9)).toNat

def target (x : Row) (t : Nat) (a : Int) : Row :=
  fun i => if i<a then template a i else run x t i

def fitted (x : Row) (t : Nat) (a : Int) :=
  repair x t (a-1) (target x t a)

theorem restoreAt (x : Row) (t : Nat) (a : Int) :
    run (fitted x t a) t=target x t a ∧
    ∀u≤t,∀i>a-1-↑t+↑u,run (fitted x t a) u i=run x u i := by
  apply restore
  intro i l
  rw [target,if_neg (by omega)]

theorem upper (x : Row) (t : Nat) (a : Int) (u : Nat) (i : Int) (l : a-↑t+↑u≤i) :
    run (fitted x t a) u i=run x u i := by
  induction u generalizing i with
  | zero => exact (restoreAt ..).2 _ (by omega) _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

abbrev past := Beam.past

def plate (t : Nat) (a : Int) (f : Fin t → Bool × Bool) :=
  Quiet.Dock.west t f (a-1) (fun i => template a i)

def install (x : Row) (t : Nat) (a : Int) : Row :=
  fun i => if i<a-↑t then plate t a (past x t a) i else x i

theorem reconstruction (x : Row) (t : Nat) (a : Int) :
    install x t a=fitted x t a := by
  funext i
  rw [install]
  split
  next l =>
    apply Quiet.Dock.solve
    · intro p u
      rw [(restoreAt ..).1,target,if_pos (by omega)]
    · intro s
      simp only [past,Beam.past,Int.sub_add_cancel]
      rw [upper _ _ _ _ _ (by omega),upper _ _ _ _ _ (by omega)]
    omega
  next l => exact (upper x t a 0 _ (by omega)).symm

theorem rays (x : Row) (t : Nat) (a : Int) (u : Nat) (i : Int) (l : a-↑t+↑u≤i) :
    run (install x t a) u i=run x u i := by
  rw [reconstruction,upper _ _ _ _ _ l]

theorem priorAt (x : Row) (t : Nat) (a i : Int) (l : i<a) :
    run (install x t a) t i=template a i := by
  rw [reconstruction,(restoreAt ..).1,target,if_pos l]

theorem holds (x : Row) (t : Nat) (a : Int) : Port (run (install x t a) t) a := by
  constructor
  · intro i l
    rw [priorAt _ _ _ _ (by omega),template,if_pos l]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<9
  · rw [word_bit _ _ h,priorAt _ _ _ _ (by omega),template,if_neg (by omega),
      show (a-9+↑i-(a-9)).toNat=i by omega]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 246<2^9) r)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
