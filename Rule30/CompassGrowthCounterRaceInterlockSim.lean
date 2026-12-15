import Rule30.CompassGrowthCounterRaceInterlockStep

/-!
A single encoding and a single instruction simulation for all
nonnegative register values. The paired inputs make their
opposite decisions after an unbounded common instruction prefix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Stop (detector)

def simulation (p : Nat) : Two.Realizes (program p) detector where
  Rel := Rel p
  finish := by
    intro c z r f
    cases r with
    | common a => exact (Store.simulation p).finish a f
    | down h i b =>
      simp only [Two.stopped,drain] at f
      split at f <;> cases f
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | common a =>
      obtain ⟨d,l,v,q⟩ := (Store.simulation p).advance a f
      exact ⟨d,l,.common v,q⟩
    | check x y i h a b => exact firstStep h a b
    | down h i b => exact downStep p h b
    | upX h i b e => exact extraStep p h b e

theorem launched (p x y : Nat) :
    (simulation p).Rel (test p 0 x y) ((encoding p).row (Growth.input x y)) := by
  rw [encoded,row]
  split
  · rename_i h
    exact Rel.check x y 0 h (Nat.zero_le _) (Nat.zero_le _)
  exact Rel.common (.first x y 0 (Nat.zero_le _) (Nat.zero_le _))

theorem correct (p x y : Nat) :
    Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) ↔
      detector.eventually ((encoding p).row (Growth.input x y)) :=
  (simulation p).correct (launched p x y)

theorem behavior (p x y : Nat) :
    detector.eventually ((encoding p).row (Growth.input x y)) ↔ x≠p ∨ Bad y :=
  (correct p x y).symm.trans (sourceHalts p x y)

theorem paired (p q : Nat) :
    let y := 13*q+12
    let a := (encoding p).row (Growth.input p y)
    let b := (encoding p).row (Growth.input p (y+1))
    let t := visit p (2+y)
    Rightmost a b (5-↑t) ∧
    (∀ j< (-5:Int)-↑t,a j=b j) ∧
    (∀ u,u+2≤t → ∀ j≥4,run a u j=run b u j) ∧
    Rel p (drain p y y) (run a t) ∧ Rel p (drain p (y+1) y) (run b t) ∧
    fromDrain p y y (run a t)=done p q 0 ∧
    fromDrain p (y+1) y (run b t)=extra p (y+1) y ∧
    step (run a t) 6=false ∧ step (run b t) 6=true ∧
    Queue.Flare.first a (t+3) ∧ (∀ u≤t+3,¬detector.fires (run b u)) := by
  let y := 13*q+12
  have h : carry y := by dsimp [carry,y];omega
  have n : ¬carry (y+1) := by unfold carry at *;omega
  have g : y/13=q := by unfold y;omega
  have f := paired_branch p h
  rw [g] at f
  dsimp only
  rw [encoded,encoded]
  change Rightmost (row p p y) (row p p (y+1)) _ ∧ _
  have v := sync p (2+y)
  refine ⟨by rw [show (5:Int)-↑(visit p (2+y))= -9-↑(time p (2+y)) by omega];exact
    pair_rightmost p p h,fun j l => pair_far p p h (Or.inl (by dsimp [y] at v ⊢;omega)),?_,?_,?_,
    f.1,f.2.1,f.2.2.1,f.2.2.2,?_,?_⟩
  · intro u l j b
    rw [row,if_pos h,row,if_neg n,short_eq]
    exact unchanged _ _ _ _ l j b
  · rw [row,if_pos h];exact .down h y (by omega)
  · rw [row,if_neg n]
    exact .common (.down (Store.start p (y+1)) y (by omega))
  · rw [row,if_pos h];exact first p y
  rw [row,if_neg n]
  exact (initial p (y+1)).before (k:=y) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
