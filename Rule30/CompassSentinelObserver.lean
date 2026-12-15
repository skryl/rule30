import Rule30.CompassSentinelCompare

/-!
Replace Seal's comparison on the original Bell geometry. After
source compilation the position-coincidence test is unnecessary.
The absolute measurements and comparison are still external.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open Seal (program tape unpack serial origin span initial left right)
open Center (Edge)
open Beam (Front)

def verify (old now : Nat) :=
  let p := program old
  let (u,v) := unpack now
  (now == serial p u v) && compare p (Bell.phase p 0) (tape old) u v

def accept (l r : Int) :=
  (span l r%64 == 2) && verify (origin l r) (span l r/64)

def observe (x : Row) (l r : Int) := accept l r && x (r+3)

def Alarm (x : Row) := ∃ l r, Edge x l ∧ Front x r ∧ observe x l r=true

def view (B : Nat) (x : Row) :=
  observe x ((Beam.left B x:Int)-B) ((B:Int)-Beam.right B x)

variable (p : Target) (w : Word)

theorem same (h : Endless p (CTS.initial p.prog w)) (e : Nat) :
    verify (initial p w) e=Seal.verify (initial p w) e := by
  rw [Seal.begin] at h
  simp only [verify,Seal.verify]
  rw [Seal.installed,Seal.source]
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.and_eq_true,valid _ _ _ _ _ h]

theorem onRow (h : Endless p (CTS.initial p.prog w)) (t : Nat) :
    observe (run (Bell.input p w) t) (left (initial p w) t) (Seal.right t)=
      Seal.observe (run (Bell.input p w) t) (left (initial p w) t) (Seal.right t) := by
  rw [observe,Seal.observe,accept,Seal.accept,Seal.original,same p w h]

theorem physical (t : Nat) :
    Alarm (run (Bell.input p w) t) ↔
    observe (run (Bell.input p w) t) (left (initial p w) t) (Seal.right t)=true := by
  constructor
  · rintro ⟨l,r,a,b,g⟩
    rw [Seal.only a (Seal.leftAt ..),Rightmost.unique b (Seal.rightAt ..)] at g
    exact g
  exact fun g => ⟨_,_,Seal.leftAt ..,Seal.rightAt ..,g⟩

theorem unbounded (h : Endless p (CTS.initial p.prog w)) (t : Nat) :
    Alarm (run (Bell.input p w) t) ↔ Seal.Alarm (run (Bell.input p w) t) := by
  rw [physical,onRow p w h,Seal.observe,Bool.and_eq_true,Seal.alarm,Seal.entry]

def input := Bell.input (target p) (load p w)

theorem detects :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ ∃ t, Alarm (run (input p w) t) := by
  rw [reaches,Seal.detects]
  exact exists_congr fun t => (unbounded _ _ (endless p w) t).symm

theorem visible (t B : Nat)
    (a : 64*initial p w+2+t≤B) (b : 6+t≤B) :
    view B (run (Bell.input p w) t)=true ↔ Alarm (run (Bell.input p w) t) := by
  obtain ⟨u,v⟩ := Seal.positions (B:=B) (Seal.leftAt p w t) (Seal.rightAt p w t)
    (by unfold left;omega) (by unfold Seal.right;omega) (by unfold left Seal.right;omega)
  rw [view,u,v,physical]

theorem finite :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, view (64*initial (target p) (load p w)+6+t) (run (input p w) t)=true := by
  rw [detects]
  exact exists_congr fun t =>
    (visible (target p) (load p w) t _ (by omega) (by omega)).symm

end Rule30.Rotor.Front.Pair.Compass.Sentinel
