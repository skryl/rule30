import Rule30.CompassBellApertureSevenFleetRun

/-!
One literal input controls the entire outcome. A single changed cell
at site 77+15n produces the first 01 at tick 1421+70n. Leaving it
untouched produces a veto every seven ticks forever.
-/
namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

theorem shiftTrain (n x : Nat) : row (train n x)=shift (15*n) (row x) := by
  induction n with
  | zero => exact (shift_zero _).symm
  | succ n ih =>
    rw [train,laid,ih,Nat.mul_succ,shifts]

theorem shiftDot (n : Nat) : dot (n+5)=shift (15*n) (dot 5) := by
  funext i
  rw [dot,shift,dot,flip,flip,wall,wall,show (i-↑(15*n:Nat))%15=i%15 by omega]
  split <;> split <;> first | rfl | omega

theorem capturedDot (m : Nat) (i : Int) (l : i≤m) :
    dot 5 i=row (capture (dot 5) m) i := by
  by_cases e : i≤0
  · rw [dot,flip,if_neg (by omega),row,left _ _ e]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,right,captured _ _ _ (by omega)]

theorem initialDot {m : Nat} (l : 1459≤m) :
    Match (capture (dot 5) m) (capture (dot 5) 1459) 1459 := by
  intro j h
  rw [captured _ _ j (by omega),captured _ _ j h]

theorem trigger (n : Nat) : First (dot (n+5)) (1421+70*n) := by
  let m := 1459+70*n
  apply localFirst (m:=m) _ (by unfold m;omega)
    (launches (initialDot (m:=m) (by unfold m;omega)) n)
  intro i l
  rw [shiftDot,shiftTrain,shift,shift,capturedDot m _ (by omega)]

def front (n : Nat) := List.ofFn (fun i : Fin (15*n+75) => wall 0 (2+↑i.val))

def wire (n : Nat) (b : Bool) := front n ++ [b]

theorem inserted (n : Nat) (b : Bool) :
    stripe.row (wire n b)=if b then wall 0 else dot (n+5) := by
  rw [encoded]
  have j : (front n).length=15*n+75 := List.length_ofFn
  funext i
  have a : seed (wire n b) i=if i=15*n+77 then b else wall 0 i := by
    by_cases lo : i<2
    · rw [if_neg (by omega)]
      by_cases c : i≤0
      · exact (leading _).stable _ c
      rw [show i=1 by omega];rfl
    by_cases hi : 15*n+77<i
    · rw [if_neg (by omega)]
      exact clear _ 0 i (by simp [wire,j];omega)
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=2+↑k := ⟨(i-2).toNat,by omega⟩
    rw [literal _ _ (by simp [wire,j];omega)]
    simp only [wire]
    by_cases z : k<(front n).length
    · rw [List.getElem_append_left z,if_neg (by omega)]
      simp only [front,List.getElem_ofFn]
    rw [List.getElem_append_right (by omega),if_pos (by omega)]
    simp [show k-(front n).length=0 by omega]
  have c : wall 0 (15*n+77)=true := by
    rw [wall,show ((15*n+77:Int)%15).toNat=2 by omega];rfl
  rw [a]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,dot,flip]
  · by_cases h : i=15*n+77
    · subst i;rw [if_pos rfl,if_pos (by omega),c];rfl
    rw [if_neg h,if_neg (by omega)]
  split
  · subst i;exact c.symm
  rfl

theorem literalTrigger (n : Nat) :
    First (stripe.row (wire n false)) (1421+70*n) ∧
    ¬alarm.eventually (stripe.row (wire n true)) ∧
    Halts CTS.next target.marked (start (wire n false)) ∧
    ¬Halts CTS.next target.marked (start (wire n true)) := by
  have a : First (stripe.row (wire n false)) (1421+70*n) := by
    rw [inserted];exact trigger n
  have b : ¬alarm.eventually (stripe.row (wire n true)) := by
    rw [inserted];exact silent
  exact ⟨a,b,(alarm_iff _).mp ⟨_,a.1⟩,fun g => b ((alarm_iff _).mpr g)⟩

end Rule30.Watched.Control.Seven.Edge
