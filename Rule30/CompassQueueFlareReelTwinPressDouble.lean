import Rule30.CompassQueueFlareReelTwinPressSingle

/-! The same write under two-pair occupancy silently installs the persistent one-pair invariant. The current head before the operation and its programmed replacement are both local. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

theorem approach (h : Pool f) (d : Nat) (l : t≤20) :
    trio (Latch.once f d (Latch.early d+t))=
      let z := evolve Latch.strip t
      (z.testBit (38-t)).toNat+2*(z.testBit (43-t)).toNat+4*(z.testBit (45-t)).toNat := by
  have u := (h.packed d).after t (m:=77-2*t) (by omega)
  have p (i : Nat) (a : 38≤i) (b : i≤45) :
      (evolve Latch.strip t).testBit (i-t)=Latch.once f d (Latch.early d+t) (↑i-36) := by
    rw [u _ (by omega),show -36+↑t+↑(i-t:Nat)=↑i-36 by omega,Latch.once,Latch.after]
    rfl
  dsimp only
  rw [p 38 (by decide) (by decide),p 43 (by decide) (by decide),p 45 (by decide) (by decide)]
  rfl

theorem installed (h : Pool f) (k : Nat) : One (cut f (pairTime k)) (pairTime k+22) := by
  rw [pure_cut h]
  let d := 1+2*k
  have e : pairTime k+22=Latch.early d+21 := by unfold pairTime Latch.early Latch.start d;omega
  have q : Stable (Latch.once f d) (pairTime k+22) := by
    intro t
    rw [e];exact h.kept d t
  have p : trio (Latch.once f d (pairTime k+22-1))=0 := by
    rw [e,show Latch.early d+21-1=Latch.early d+20 by omega,approach h d (by decide)]
    rfl
  have b : trio (Latch.once f d (pairTime k+22-2))=7 := by
    rw [e,show Latch.early d+21-2=Latch.early d+19 by omega,approach h d (by decide)]
    rfl
  have a : Latch.Guard (Latch.once f d (pairTime k+22)) 0 := q 0
  have z : Latch.once f d (pairTime k+22) 2=true := a.1 2 (by decide)
  refine ⟨h.one_quiet _,by unfold pairTime;omega,q,p,?_⟩
  change read (Latch.once f d) _=_
  rw [read,decode,z,Bool.not_true,Bool.and_false,tag,pattern a (by decide),p,b]
  rfl

theorem double_switch (h : Pool f) (k : Nat) : Switch f (pairTime k) 1 := by
  have u : f (pairTime k+1) 2=true := by
    rw [h _ _ (by decide),same (j:=40+39*7) (by unfold pairTime;omega)];rfl
  have w : f (pairTime k+1) 7=false := by
    rw [h _ _ (by decide),same (j:=45+39*7) (by unfold pairTime;omega)];rfl
  have b : f (pairTime k+1) 9=true := by
    rw [h _ _ (by decide),same (j:=47+39*7) (by unfold pairTime;omega)];rfl
  refine ⟨?_,?_,b,view_copy (fun i e => untouched f e),?_,?_,(installed h k).2.2.2.2⟩
  · rw [read,decode,h (pairTime k) 2 (by decide),same (j:=40+39*6) (by unfold pairTime;omega),
      show bit (40+39*6)=true by decide,Bool.not_true,Bool.and_false,tag,
      clean h (r:=6) (by unfold pairTime;omega),clean h (r:=5) (by unfold pairTime;omega),
      clean h (r:=4) (by unfold pairTime;omega)]
    rfl
  · rw [read,decode,u,Bool.not_true,Bool.and_false,tag,
      clean h (r:=7) (by unfold pairTime;omega),clean h (r:=6) (by unfold pairTime;omega),
      clean h (r:=5) (by unfold pairTime;omega)]
    rfl
  · have e : push (f (pairTime k+1)) 2=true := u
    have p : trio (push (f (pairTime k+1)))=1 := by
      simp only [trio,push,Int.reduceEq,if_true,if_false,Bool.false_eq_true,u,w];rfl
    rw [high_cut,decode,e,Bool.not_true,Bool.and_false,tag,p,
      clean h (r:=6) (by unfold pairTime;omega),clean h (r:=5) (by unfold pairTime;omega)]
    rfl
  rw [pressed];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press
