import Rule30.TrackSpoolSpindlePortalShadeLatchRotorOddWall

/-!
A 35-ray register stores an eight-phase clock and an independent
three-valued marker. The same western background advances every
clock indefinitely and preserves every marker. A single zero ray
and three ticks transfer the phase to the nine-ray processor.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 7800
set_option maxHeartbeats 9200000

namespace Shade.Latch.Rotor.Memory
open Five.Break (Gate)
abbrev Mark := Fin 3

def choose (m : Mark) (x y z : Nat) := if m=0 then x else if m=1 then y else z

def raw (j : Index) (m : Mark) : Nat :=
  match j.val with
  | 0 => choose m 0x732f93504 0x732f8acf1 0x732f8ad3b
  | 1 => choose m 0x7c4660eac 0x7c466952d 0x7c466978b
  | 2 => choose m 0x73448dad5 0x73449c287 0x73449c369
  | 3 => choose m 0x7ce40bf7a 0x7ce407e5d 0x7ce407efc
  | 4 => choose m 0x733899873 0x73388d18d 0x73388d0e3
  | 5 => choose m 0x7c4e823dc 0x7c4e8b92b 0x7c4e8bbba
  | 6 => choose m 0x7342d629f 0x7342c9e05 0x7342c9bbb
  | _ => choose m 0x7cee7aa44 0x7cee505cc 0x7cee507bb

def phase (a : Bool) : Index := if a then 1 else 5
def marked (m : Mark) : Bool := m != 0
def frame (j : Index) (m : Mark) (s : Tape) := Rec.concat (raw j m).testBit 35 s

variable {x s : Tape} {n : Nat} {j : Index} {m : Mark} {a : Bool}

theorem pins (a : Bool) (m : Mark) :
    (raw (phase a) m).testBit 10=a ∧ (raw (phase a) m).testBit 12=marked m := by
  decide +revert +kernel

theorem pair (d : drop x n=frame (phase a) m s) :
    x (n+10)=a ∧ x (n+12)=marked m := by
  have u := (Stage.unpack d).1
  exact ⟨(u 10 (by decide)).trans (pins a m).1,(u 12 (by decide)).trans (pins a m).2⟩

theorem combine (h : Window x n 35 (raw j m).testBit) (d : drop x (n+35)=s) :
    drop x n=frame j m s := by
  funext i
  rw [frame,Rec.concat]
  split
  · exact h i (by assumption)
  have u := congrFun d (i-35)
  rw [drop,show n+35+(i-35)=n+i by omega] at u
  exact u

def pass (j : Index) (m : Mark) : Gate :=
  ⟨raw j m,35,6,46,35,raw (j+2) m,digits "0212"⟩

theorem checkPass (j : Index) (m : Mark) : (pass j m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem next (l : 2≤n) (d : drop x n=frame j m (Odd.flip s)) :
    drop (steps x 4) (n+6)=frame (j+2) m s := by
  obtain ⟨h,w⟩ := Stage.unpack d
  obtain ⟨p,u⟩ := Five.Break.Gate.run (s:=s) (checkPass j m) l h w
  exact combine p u

def transfer (j : Index) (m : Mark) : Gate :=
  ⟨raw j m,35,1,0,9,word j,digits "221"⟩

theorem checkTransfer (j : Index) (m : Mark) : (transfer j m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem release (l : 2≤n) (d : drop x n=frame j m ((transfer 0 0).load s)) :
    drop (steps x 3) (n+27)=join j s := by
  obtain ⟨h,w⟩ := Stage.unpack d
  obtain ⟨p,u⟩ := Five.Break.Gate.run (s:=s) (checkTransfer j m) l h w
  exact together p u

def clock (j : Index) : Nat → Index
  | 0 => j
  | k+1 => clock j k+2

theorem endless (l : 2≤n) (d : drop x n=frame j m Odd.wall) (k : Nat) :
    drop (steps x (4*k)) (n+6*k)=frame (clock j k) m Odd.wall := by
  induction k with
  | zero => exact d
  | succ k ih =>
    rw [Odd.loaded] at ih
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,clock]
    exact next (by omega) ih

theorem lap (j : Index) (k : Nat) : clock j (4*k)=j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,clock,clock,clock,clock,ih]
    exact (by decide +kernel : ∀q : Index,q+2+2+2+2=q) j

theorem stored (l : 2≤n) (d : drop x n=frame (phase a) m Odd.wall) (k : Nat) :
    steps x (16*k) (n+24*k+10)=a ∧ steps x (16*k) (n+24*k+12)=marked m := by
  have h := endless l d (4*k)
  rw [lap,←Nat.mul_assoc,←Nat.mul_assoc] at h
  exact pair h

end Shade.Latch.Rotor.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
