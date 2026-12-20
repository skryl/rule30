import Rule30.TrackSpoolSpindleThreadPeriodic

/-!
A live, composable cycle. The first sweep may execute any supplied
sequence w. The remaining sweeps all execute the same controller u
on the answer emitted by the previous sweep, on one orbit. No
operand of the first sweep appears in the periodic background.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Rule30.Forward (Op)
open Ruler (frame)
set_option maxHeartbeats 6500000
set_option maxRecDepth 5500

def loop (b : Bool) (w u : Nat → Op) (n : Nat) : Row := fun r =>
  if r<cut 0 (n+1) then cold u n 0 r else board b w n [] r
def back (j : Int) (n : Nat) := j-↑(stride n)

structure Armed (x : Row) (j : Int) (b : Bool) (w u : Nat → Op) (n : Nat) : Prop where
  localRun : Mounted x j b w n []
  west : ∀r,r<cut j (n+1) → x r=cold u n j r

variable {x : Row} {j : Int} {w u : Nat → Op} {b : Bool} {n : Nat}

theorem back_eq (j : Int) (n : Nat) : back j n+549=endAt j n := by
  rw [back,stride_eq];unfold endAt cut;omega

theorem launch (b : Bool) (w u : Nat → Op) (n : Nat) :
    Armed (loop b w u n) 0 b w u n := by
  refine ⟨Ready.live ?_ ?_,fun _ h => if_pos h⟩
  · intro i l
    rw [loop,Int.zero_add]
    split
    · rename_i p
      unfold cut at p
      rw [show (548:Int)-↑i=0+548-↑i by omega,coldField,first u n i l]
      unfold strip
      simp only [if_neg (show ¬i<549 by omega),if_neg (show ¬i-549<456*(n+1) by omega)]
    rw [board]
    dsimp only
    rw [if_pos (by omega),show (548-((548:Int)-↑i)).toNat=i by omega,if_pos l]
  intro r l
  rw [loop,if_neg (by unfold cut;omega)]
  exact (installed b w n []).openGate.2 r l

theorem repeatable (v : X x (j+549) b) (p : ∀i : Nat,x (j+548-↑i)=field u n i) :
    Armed x j b u u n := by
  refine ⟨Ready.live (fun i l => (p i).trans (first u n i l)) v,?_⟩
  intro r l
  unfold cut at l
  rw [show r=j+548-↑(j+548-r).toNat by omega,p,coldField]

theorem Armed.restored (h : Armed x j b w u n) (i : Nat) :
    frame x (time n) (endAt j n-1-↑i)=field u n i := by
  rw [h.localRun.quiet.equal (coldQuiet u n j) h.west _ (by omega),coldCycle]

theorem Armed.next (h : Armed x j b w u n) :
    Armed (frame x (time n)) (back j n) (folded b w n) u u n := by
  apply repeatable
  · rw [back_eq];exact h.localRun.run.2.1
  intro i
  rw [show back j n+548-↑i=endAt j n-1-↑i by have := back_eq j n;omega,h.restored]

theorem Armed.switched (h : Armed x j b w u n) (d : Bool) :
    Armed (frame (edit x j d) (time n-41)) (back j n) (folded d w n) u u n := by
  apply repeatable
  · rw [back_eq];exact (h.localRun.edited d).2.1
  intro i
  rw [show back j n+548-↑i=endAt j n-1-↑i by have := back_eq j n;omega,
    h.localRun.unchanged d _ (by omega),h.restored]

theorem background (u : Nat → Op) (n : Nat) :
    ∃a d,0<d ∧ a+d≤2^(2*time n)+456*(n+1) ∧
    ∀b w,∀i : Nat,loop b w u n (-1-↑(a+i+d:Nat))=loop b w u n (-1-↑(a+i:Nat)) := by
  obtain ⟨m,d,l,t,f⟩ := periodic u n
  let a := m+456*(n+1)
  refine ⟨a,d,l,by unfold a;omega,?_⟩
  intro b w i
  rw [loop,loop,if_pos (by unfold cut a;omega),if_pos (by unfold cut a;omega),cold,cold,
    if_pos (by omega),if_pos (by omega)]
  let r := 549+456*(n+1)+i
  rw [show ((0:Int)+548-(-1-↑(a+i+d:Nat))).toNat=m+r+d by unfold r a;omega,
    show ((0:Int)+548-(-1-↑(a+i:Nat))).toNat=m+r by unfold r a;omega,f]

end Rule30.TrackSpool.Spindle.Thread
