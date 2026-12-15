import Rule30.WatchHeadSentryAlarm

/-! The active part is a growing word with a known twenty-bit driving sequence. No observation decides which update to use. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Pulse (Word)
open CTS (Program)
open Watched (tick)
open Watched.Control (ground clock build)

def line (t : Nat) := (0xf197f:Nat).testBit (t%20)

def drive (y : Nat) : Nat → Nat
  | 0 => y
  | t+1 => Watched.tick (line t) (drive y t)

def cycle (y : Nat) := drive y 20

theorem tone {y : Nat} (a : valid y) (b : active y=false) (t : Nat) (h : t<20) :
    (word y t).testBit 27=line t := by
  have v : ∀ j : Fin 20, (table false j.val).1.testBit 27=line j.val := by decide +kernel
  have g := (stage a t h).1
  rw [accepts,b,if_neg (by omega)] at g
  rw [Watched.initial _ 28 27 (by decide),g.1]
  exact v ⟨t,h⟩

theorem shift (c : Bool) (x : Nat) :
    Watched.tick c x >>> 28=Watched.tick (x.testBit 27) (x >>> 28) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_shiftRight,show 28+0=27+1 by decide,Watched.tick_next,Watched.tick_zero,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  | succ i =>
    rw [Nat.testBit_shiftRight,←Nat.add_assoc,Watched.tick_next,Watched.tick_next,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_assoc]

theorem strip {y : Nat} (a : valid y) (b : active y=false) (t : Nat) (h : t≤20) :
    word y t >>> 28=drive y t := by
  induction t with
  | zero => rw [word,drive,Nat.shiftRight_eq_div_pow,pack,core];omega
  | succ t ih =>
    rw [word,drive,shift,tone a b _ (by omega),ih (by omega)]

theorem runCycle {y : Nat} (a : valid y) (b : active y=false) :
    valid (cycle y) ∧ run (installed y) 20=installed (cycle y) := by
  have g : advance y=cycle y := by
    rw [advance,←Nat.shiftRight_eq_div_pow]
    exact strip a b _ (by decide)
  rw [←g]
  exact restored a b

def machine (q : Bool) : Simulation cycle stop (alarm q) where
  Rel y x := valid y ∧ x=installed y
  finish := by
    rintro y _ ⟨h,rfl⟩ g
    exact ⟨_,(accepted h g q).1⟩
  advance := by
    rintro y _ ⟨h,rfl⟩ g
    have a : active y=false := Bool.eq_false_iff.mpr g
    have p := runCycle h a
    exact ⟨20,by decide,⟨p.1,p.2⟩,missed h a q⟩

theorem exactCycle {y : Nat} (h : valid y) (q : Bool) :
    (alarm q).eventually (installed y) ↔ Halts cycle stop y :=
  ((machine q).correct (show (machine q).Rel y (installed y) from ⟨h,rfl⟩)).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry
