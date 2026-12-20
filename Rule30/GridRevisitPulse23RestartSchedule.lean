import Rule30.GridRevisitPulse23RestartStream

/-!
An increasing sequence of ordinary Rule 30 times, independent of the input bit and any computed result. Each test contact is the literal starting value for the arithmetic leading to the next contact.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart.Stream

def depth (f : Program) (j : Nat) := site f (j+1)+used f (j+1)+10
def time (f : Program) (j : Nat) := RingScan.date (depth f j) (used f j+1)
def point (f : Program) (j : Nat) : Int := ↑(time f j)-↑(site f j+8 : Nat)
def read (f : Program) (b : Bool) (j : Nat) :=
  Rule30.run (row (start b f)) (time f j) (point f j)

private theorem bounds (f : Program) (j : Nat) :
    used f (j+1)+1≤depth f j ∧ site f j+8<depth f j ∧ depth f j<depth f (j+1) := by
  unfold depth
  simp only [site,used]
  unfold rays ticks
  omega

theorem order (f : Program) (j : Nat) : time f j<time f (j+1) := by
  have a := bounds f j
  have r := Rec.elapsed (fun _ => false) (depth f j) (depth f (j+1)) (used f j+1)
    (ticks (f j)) (site f j+8) (by rw [used] at a;omega) a.2.2 a.2.1
  rw [time,time,used,show used f j+ticks (f j)+1=used f j+1+ticks (f j) by omega]
  exact r.1

variable {f : Program} {b : Bool}

theorem raw (l : Valid f b) (j : Nat) : read f b j=(count f b j==0) := by
  have a := bounds f j
  have e := observe (start b f) (depth f j) (used f j+1) (site f j+8)
    (by rw [used] at a;omega) a.2.1
  simpa only [read,point,time,atTime,Cascade.frame,Int.zero_add] using e.trans (wire l j).pin

theorem loop (l : Valid f b) (j : Nat) :
    read f b (j+1)=(value (f j) (read f b j).toNat==0) := by
  rw [raw l,raw l,count,action]

end Restart.Stream

end Rule30.Grid.Revisit.Pulse23
