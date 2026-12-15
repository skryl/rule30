import Rule30.WatchHeadForkCompiler

/-! A reference receiver with no incoming pulse. It advances
by ordinary Rule 30, with a fixed upper period. An incoming count
of k agrees with it below the cut for the first 15k ticks, including
the row of arrival. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

structure Receiver where
  j : Int
  stages : Script
  jobs : Program
  good : HeadFork.valid false stages

namespace Receiver

variable (e : Receiver)

def upper (r : Int) := (belt (8+(r-e.j).toNat/30)).testBit ((r-e.j).toNat%30)
def next := layout (e.j-4) e.stages e.jobs
def seed := paste e.upper (gate e.j e.next) e.j

theorem installed : Below e.seed (gate e.j e.next) e.j := by
  intro i l
  rw [seed,paste,if_pos l]

theorem ambient (n t : Nat) :
    Has (frame e.seed t) (e.j+30*↑n) 30 (belt (8+n+t)) := by
  induction t generalizing n with
  | zero =>
    intro i l
    rw [origin,Nat.add_zero,seed,paste,if_neg (by omega),upper,
       show (e.j+30*↑n+↑i-e.j).toNat/30=n by omega,
       show (e.j+30*↑n+↑i-e.j).toNat%30=i by omega]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply HeadLift.boundary (ih n)
    have a := HeadLift.guard (ih (n+1)) 0 (by decide)
    rw [origin,Nat.add_zero,show e.j+30*↑(n+1:Nat)=e.j+30*↑n+30 by omega,
      show 8+(n+1)+t=8+n+t+1 by omega] at a
    exact a

theorem rail (t : Nat) : Rail (frame e.seed t) e.j (8+t) := by
  have h := HeadLift.guard (e.ambient 0 t) 0 (by decide)
  simpa only [origin,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] using h

theorem reset (k : Nat) (i : Int) (l : e.j≤i) : frame e.seed (15*k) i=e.seed i := by
  let n := (i-e.j).toNat/30
  let r := (i-e.j).toNat%30
  have b : r<30 := by unfold r;omega
  have h := e.ambient n (15*k) r b
  have h' := e.ambient n 0 r b
  rw [show belt (8+n+15*k)=belt (8+n) by unfold belt;congr 1;omega,
    show e.j+30*↑n+↑r=i by unfold n r;omega] at h
  rw [origin,Nat.add_zero,show e.j+30*↑n+↑r=i by unfold n r;omega] at h'
  exact h.symm.trans h'

theorem right (i : Int) (l : e.j≤i) : e.seed (i+450)=e.seed i := by
  rw [seed,paste,paste,if_neg (by omega),if_neg (by omega),upper,upper]
  rw [show 8+(i+450-e.j).toNat/30=8+(i-e.j).toNat/30+15 by omega,
    show (i+450-e.j).toNat%30=(i-e.j).toNat%30 by omega]
  unfold belt
  rw [show (8+(i-e.j).toNat/30+15)%15=(8+(i-e.j).toNat/30)%15 by omega]

theorem start : Running (frame e.seed 1) (e.j-4) false e.stages e.jobs := by
  have z := e.rail 0
  have r := (e.rail 1).1
  rw [origin] at z
  have g := gateBits e.installed
  refine ⟨?_,gateLow e.installed⟩
  obtain ⟨u,v,w,y⟩ := g.bits
  have m : (e.seed e.j || e.seed (e.j+1))=false := z.2
  have a := (Bool.or_eq_false_iff.mp m).1
  intro i l
  rw [HeadGauge.tick]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with d|d|d|d|d
  · rw [d,show e.j-4+↑(0:Nat)=e.j-4 by omega,
      show e.j-4+1=e.j-3 by omega,show e.j-4+2=e.j-2 by omega,u,v,w];rfl
  · rw [d,show e.j-4+↑(1:Nat)=e.j-3 by omega,
      show e.j-3+1=e.j-2 by omega,show e.j-3+2=e.j-1 by omega,v,w,y];rfl
  · rw [d,show e.j-4+↑(2:Nat)=e.j-2 by omega,
      show e.j-2+1=e.j-1 by omega,show e.j-2+2=e.j by omega,w,y,a];rfl
  · rw [d,show e.j-4+↑(3:Nat)=e.j-1 by omega,
      show e.j-1+1=e.j by omega,show e.j-1+2=e.j+1 by omega,y]
    change _=(false ^^ (e.seed e.j || e.seed (e.j+1)))
    rw [m];rfl
  rw [d,show e.j-4+↑(4:Nat)=e.j by omega,←HeadGauge.tick,r]
  rfl

end Receiver

end Rule30.HeadShadow
