import Rule30.CompassSealScanRead

/-!
The index reader can replace Seal's unbounded repacking check
on the compiled source. There is no iteration of source steps.
The absolute positions still have to be measured externally.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)
open Seal (initial origin span serial)
open Center (Edge)
open Beam (Front)

variable (p : Target)

def accept (l r : Int) :=
  (span l r%64 == 2) && check p (origin l r) (span l r/64)

def observe (x : Row) (l r : Int) := accept p l r && x (r+3)

def Alarm (x : Row) := ∃ l r, Edge x l ∧ Front x r ∧ observe p x l r=true

theorem agrees (w : Word) (h : Sentinel.Endless p (CTS.initial p.prog w)) (e : Nat) :
    check p (initial p w) e=Seal.verify (initial p w) e := by
  rw [Seal.begin] at h
  rw [Bool.eq_iff_iff,checked,Seal.verified]
  exact exists_congr fun u => exists_congr fun v =>
    and_congr_right fun _ => Sentinel.valid _ _ _ _ _ h

theorem row (w : Word) (h : Sentinel.Endless p (CTS.initial p.prog w)) (t : Nat) :
    Alarm p (run (Bell.input p w) t) ↔ Seal.Alarm (run (Bell.input p w) t) := by
  unfold Alarm Seal.Alarm
  refine exists_congr fun l => exists_congr fun r =>
    and_congr_right fun a => and_congr_right fun b => ?_
  rw [observe,Seal.observe,accept,Seal.accept,Seal.only a (Seal.leftAt ..),
    Rightmost.unique b (Seal.rightAt ..),Seal.original,agrees _ _ h]

theorem detects (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, Alarm (Sentinel.target p) (run (Sentinel.input p w) t) := by
  rw [Sentinel.reaches,Seal.detects]
  exact exists_congr fun t => (row _ _ (Sentinel.endless p w) t).symm

end Rule30.Rotor.Front.Pair.Compass.SealScan
