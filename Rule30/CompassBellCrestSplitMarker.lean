import Rule30.CompassBellCrestSplitControl
import Rule30.CompassBellCrestRelayMarker

/-!
The common size is recorded by the outermost one. At a fixed
size the two sides of the installation recover their operands
separately. Neither recovery procedure uses the comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Watched.Control.Seven (wall)
open Watched.Control.Seven.Edge
open Relay (End)

theorem enoughEnd (h : Nat) : 100+100*limit h≤endAt h := by
  cases h <;> rw [endAt] <;> omega

theorem higher {h k : Nat} (g : h<k) : endAt h+100*limit h<endAt k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [endAt]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with t|t
    · specialize ih t;omega
    subst k;omega

theorem far {h m : Nat} (l : m<2^h) : reach (distance h m)<endAt h := by
  have := enoughEnd h
  unfold reach limit distance at *;omega

theorem marker (a : Input) : End a.row (↑(endAt a.h)) := by
  have := far a.left
  refine ⟨?_,?_⟩
  · rw [Input.row,east _ _ _ _ (by omega),ship,if_neg (by omega),decide_eq_true rfl]
  intro i g
  rw [Input.row,east _ _ _ _ (by omega),ship,if_neg (by omega),decide_eq_false (by omega)]

variable {h m n r s : Nat}

theorem recoverM (e : board h m n=board h r s) : m=r := by
  have z : ship h m=ship h r := by
    funext i
    by_cases l : i≤0
    · rw [opening _ _ i l,opening h r i l]
    rw [←east h _ n _ (by omega),←east h r s _ (by omega),e]
  have v := arrival h m
  rw [z] at v
  have g := arrival h r
  rcases Nat.lt_trichotomy (deadline h m) (deadline h r) with b|b|b
  · exact False.elim (g.2 _ b v.1)
  · unfold deadline distance at b;omega
  exact False.elim (v.2 _ b g.1)

private theorem separate (l : n<s) :
    window 0 (deadline h n) (wall 0)≠window 0 (deadline h s) (wall 0) := by
  intro f
  have z : Stable (wall 0) := fun _ _ => rfl
  have q : ∀ i<deadline h n,¬Watched.alarm.fires (run (wall 0) i) :=
    fun i _ b => Watched.Control.Seven.Edge.silent ⟨i,b⟩
  have g : run (window 0 (deadline h n) (wall 0)) (deadline h n) 0=true :=
    locked z q (Nat.le_refl _) 0
  rw [f,centerWindow z q (by unfold deadline distance;omega),Watched.Control.Seven.clock,
    decide_eq_false (by unfold deadline;omega)] at g
  contradiction

theorem recoverN (e : board h m n=board h r s) : n=s := by
  have z : window 0 (deadline h n) (wall 0)=window 0 (deadline h s) (wall 0) := by
    funext i
    unfold window
    split
    · next l => rw [←west h m _ i l,←west h r _ i l,e]
    rfl
  rcases Nat.lt_trichotomy n s with b|b|b
  · exact False.elim (separate b z)
  · exact b
  exact False.elim (separate b z.symm)

theorem recover {a b : Input} (g : a.h=b.h) (e : a.row=b.row) : a=b := by
  rcases a with ⟨h,m,n,_,_⟩
  rcases b with ⟨k,r,s,_,_⟩
  change h=k at g
  subst k
  change board h m n=board h r s at e
  have := recoverN e
  have := recoverM e
  subst r s
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
