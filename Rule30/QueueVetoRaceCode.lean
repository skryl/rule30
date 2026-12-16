import Rule30.QueueVetoRaceSource

/-! The same 25-cell footprint on a phase-2 Flare boundary.
The two program pins are the only sites varying with the job. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def data (a b : Bool) := 115+8*a.toNat+4*b.toNat
def literal (a b : Bool) := 330+(data a b <<< 18)
def row (a b : Bool) : Row := fun x =>
  if x<14 then bit (2+(x-14)) else (literal a b).testBit (x-14).toNat

variable (a b c d : Bool)

theorem base : Base (row a b) 14 2 := fun _ h => if_pos h

theorem patch : Top (row a b) 14 (literal a b) := by
  intro i
  rw [row,if_neg (by omega),show ((14:Int)+↑i-14).toNat=i by omega]

theorem start : Top (row a b) 32 (data a b) := by
  have h := (patch a b).higher 18
  rw [show literal a b >>> 18=data a b by cases a <;> cases b <;> decide] at h
  exact h

theorem blank (x : Int) (h : x≥39) : row a b x=false := by
  have t := start a b (x-32).toNat
  rw [show 32+((↑(x-32).toNat):Int)=x by omega] at t
  rw [t,Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le (show data a b<2^7 by cases a <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem pins : row a b 35=a ∧ row a b 34=b := by cases a <;> cases b <;> decide +kernel

theorem fixed (x : Int) (e : x≠35) (f : x≠34) : row a b x=row c d x := by
  by_cases l : x<14
  · rw [base _ _ x l,base _ _ x l]
  by_cases r : x≥39
  · rw [blank _ _ x r,blank _ _ x r]
  have h := patch a b (x-14).toNat
  have k := patch c d (x-14).toNat
  rw [show 14+((↑(x-14).toNat):Int)=x by omega] at h k
  rw [h,k]
  exact (by decide +kernel : ∀a b c d,∀j : Fin 25,j.val≠20 → j.val≠21 →
    (literal a b).testBit j.val=(literal c d).testBit j.val) a b c d
    ⟨(x-14).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)

theorem noShortcut (x : Int) : ¬∀a b,row a b x=answer a b := by
  intro h
  by_cases g : x=35
  · subst x
    have u := h false false
    rw [(pins ..).1] at u
    contradiction
  by_cases f : x=34
  · subst x
    have u := h false false
    rw [(pins ..).2] at u
    contradiction
  have u := fixed false false true false x g f
  rw [h,h] at u
  contradiction

def offset : Nat → Nat
  | 0 => 5
  | 1 => 3
  | 2 => 2
  | _ => 0

def mask (a b : Bool) : Key
  | 1 => a
  | 2 => b
  | _ => true



end Rule30.QueueVeto.Race
