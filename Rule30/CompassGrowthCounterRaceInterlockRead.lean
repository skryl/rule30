import Rule30.CompassGrowthCounterRaceInterlockCode

/-!
The short register and its successor share the earlier raw
decisions. At the disputed DEC Y the same receiver observes
zero with stop on the short input and nonzero with carry on the
long input. The short input first rings three ticks after it.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Stop (detector)

variable {p x y i : Nat}

theorem shield (p x y : Nat) {t : Nat} (l : t≤meet p+34) (j : Int) (b : -2≤j) :
    run (short p x y) t j=run (board p x (plan (y+1))) t j := by
  apply light_cone
  intro k u _
  apply short_far
  unfold time visit;unfold meet at l;omega

theorem before (p x y : Nat) {t : Nat} (l : t≤meet p+34) :
    detector.fires (run (short p x y) t) ↔
      detector.fires (run (board p x (plan (y+1))) t) := by
  rw [Stop.fires,Stop.fires,Queue.Flare.lit,Queue.Flare.lit,shield _ _ _ l _ (by decide),
    shield _ _ _ l _ (by decide),shield _ _ _ l _ (by decide),shield _ _ _ l _ (by decide)]

theorem compare (y : Nat) (a : i≤p) (b : i≤x) :
    let z := run (short p x y) (meet i)
    z 13=decide (i=x) ∧ step z 7=decide (i=p) := by
  have l : meet i≤meet p+34 := by unfold meet base;omega
  have f := compareRead (plan (y+1)) a b
  dsimp only
  rw [step,shield _ _ _ l _ (by decide),shield _ _ _ l _ (by decide),
    shield _ _ _ l _ (by decide),shield _ _ _ l _ (by decide)]
  exact ⟨f.1,f.2.1⟩

theorem fromX (y : Nat) (a : i≤p) (b : i≤x) :
    Two.step (program p) (test p i (x-i) y)=
      branchX p i (x-i) y (run (short p x y) (meet i)) := by
  rw [Store.fromX y a b,branchX,branchX,(compareRead _ a b).1,(compareRead _ a b).2.1,
    (compare y a b).1,(compare y a b).2]

theorem first (p y : Nat) :
    Queue.Flare.first (short p p y) (visit p (2+y)+3) := by
  rw [short_eq]
  exact alarm (initial p (y+1)) (by omega)

theorem marker (p : Nat) (b : i≤y) :
    let w := run (short p p y) (visit p (2+i))
    zero w=decide (i=y) ∧ (i=y → stop w=true) := by
  have a := Store.start p (y+1)
  rw [short_eq]
  dsimp only
  have l (z : Row) : zero z= !localRule (z 5) (z 6) (z 7) := rfl
  have u (z : Row) : stop z= !localRule (z 4) (z 5) (z 6) := rfl
  by_cases h : i=y
  · subst i
    obtain ⟨f,g,v,w⟩ := changed a (k:=y) (by omega)
    simp [l,u,f,g,v,w,localRule]
  have q (j : Int) (e : 4≤j) :=
    unchanged (board p p (plan (y+1))) p 2 y (t:=visit p (2+i)) (by unfold visit;omega) j e
  obtain ⟨_,c,d,e⟩ := ordinary a (k:=i) (by omega)
  rw [l,q _ (by decide),q _ (by decide),q _ (by decide),c,d,e,decide_eq_false h]
  exact ⟨rfl,fun f => False.elim (h f)⟩

theorem terminal (a : carry y) : 0<y ∧ hit (phase y)=true := by
  unfold carry at a
  rw [show phase y=phase 12 by apply Fin.ext;dsimp [phase];omega]
  exact ⟨by omega,by decide +kernel⟩

theorem fromY (p : Nat) (h : carry y) (b : i≤y) :
    Two.step (program p) (drain p y i)=fromDrain p y i (run (short p p y) (visit p (2+i))) := by
  have f := marker p b
  simp only [down_step _ _ _ b,fromDrain,f.1,decide_eq_true_eq]
  by_cases e : i=y
  · subst i;rw [if_pos rfl,if_pos rfl,f.2 rfl,(terminal h).2]
  rw [if_neg e,if_neg e]

theorem paired_branch (p : Nat) (h : carry y) :
    let a := run (row p p y) (visit p (2+y))
    let b := run (row p p (y+1)) (visit p (2+y))
    fromDrain p y y a=done p (y/13) 0 ∧ fromDrain p (y+1) y b=extra p (y+1) y ∧
    step a 6=false ∧ step b 6=true := by
  have n : ¬carry (y+1) := by unfold carry at *;omega
  have d := branch (Store.start p (y+1)) (k:=y) (by omega) h
  have f := (marker p (Nat.le_refl y))
  rw [row,if_pos h,row,if_neg n]
  dsimp only
  rw [fromDrain,f.1,decide_eq_true rfl,if_pos rfl,if_neg (Nat.ne_of_gt (terminal h).1),
    f.2 rfl,if_pos rfl,short_eq]
  exact ⟨rfl,d.1,d.2.2.2,d.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
