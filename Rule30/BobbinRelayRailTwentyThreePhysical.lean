import Rule30.BobbinRelayRailTwentyThree
import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwentyThreeStrobe

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short.Twin
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

/-! Two finite headers, a common plate and an otherwise arbitrary west.
The same one-ray strobe is visible at the stated dates on the original
Rule 30 orbit. -/
namespace Port

def runPin (x : Tape) (r j : Nat) :=
  (Rule30.run (row x) (time j+1) (↑(time j+1)-↑r),
   Rule30.run (row x) (time j+2) (↑(time j+2)-↑r))

theorem coordinates (x : Tape) (r j : Nat) : runPin x r j=output x r j := by
  rw [output,←run_eq,←run_eq]
  simp only [atTime,Cascade.frame,Int.zero_add,runPin]

theorem schedule {x : Tape} {n k : Nat} {b : Bool} (hn : 2≤n)
    (h : Future x n (front u k ++ trigger)) (w : Window x n width (plate b))
    (l : x (n+width)=true) :
    (∀ j<k,runPin x (n+width) j=(false,false)) ∧
    runPin x (n+width) k=(true,phase b k) := by
  refine ⟨fun j hj => ?_,?_⟩ <;> rw [coordinates]
  · exact quiet hn h w l hj
  exact pulse hn h w l

def header (a : Bool) : Nat := if a then 0x86015f else 0xaca1e9
def body (b : Bool) (s : Tape) := Rec.concat (plate b) width (Rec.concat (fun _ => true) 1 s)
def tape (a b : Bool) (s : Tape) := Rec.concat (header a).testBit 24 (body b s)

theorem launch (a b : Bool) (s : Tape) :
    Future (tape a b s) 24 (front u a.toNat ++ trigger) := by
  have t : Live.fits 22 (header a) (front u a.toNat ++ trigger)=true := by
    cases a <;> decide +kernel
  apply Live.fits_ok _ t
  intro i hi
  rw [Nat.zero_add,tape,Rec.concat,if_pos hi]

theorem trial (a b : Bool) (s : Tape) :
    (∀ j<a.toNat,runPin (tape a b s) 266 j=(false,false)) ∧
    runPin (tape a b s) 266 a.toNat=(true,b ^^ a) := by
  have w : Window (tape a b s) 24 width (plate b) := by
    intro i hi
    change drop (tape a b s) 24 i=_
    rw [tape,Rec.tail,body,Rec.concat,if_pos hi]
  have l : tape a b s (24+width)=true := by
    change drop (tape a b s) (24+width) 0=true
    rw [Rec.split,tape,Rec.tail,body,Rec.tail];rfl
  rw [show (b ^^ a)=phase b a.toNat by cases a <;> cases b <;> rfl]
  exact schedule (by decide) (launch a b s) w l

end Port

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
