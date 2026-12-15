import Rule30.DoubleLiveRouteScaleStep

/-!
Each transfer turn in full. All credits are ordinary INC instructions,
the controller advances once per real pair, and its resulting state
selects the next reload rate. On the physical side the same unedited
row supplies the whole next pass and the interval of silence before it.
-/
namespace Rule30.Two.Scale
open Halve (side swap_side)

variable {p m n k u x y : Nat} {Q : Type} {z : Row} {fast : Bool} {q : Q}

theorem then_more {A : Type} (f : A → A) (s : A) (i j : Nat) :
    iterateSource f s (i+j)=iterateSource f (iterateSource f s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,ih];rfl

variable (tab : Table Q)

theorem credits (i : Fin (rate p fast)) :
    iterateSource (step (program p tab)) (credit p k fast q x y i) (rate p fast-i.val)=
      test p k fast (tab.advance q) x (y+1) false := by
  have aux (d : Nat) (j : Fin (rate p fast)) (e : j.val+d=rate p fast) :
      iterateSource (step (program p tab)) (credit p k fast q x y j) d=
        test p k fast (tab.advance q) x (y+1) false := by
    induction d generalizing j with
    | zero => have := j.isLt;omega
    | succ d ih =>
      rw [iterateSource,credit,received,pay]
      split
      · rename_i h
        rw [Nat.add_assoc]
        exact ih ⟨j.val+1,h⟩ (by dsimp;omega)
      have l : d=0 := by omega
      subst d
      rw [iterateSource,Nat.add_assoc,e,← Nat.mul_succ]
      rfl
  exact aux _ i (Nat.add_sub_of_le (Nat.le_of_lt i.isLt))

theorem pair (k x y : Nat) (fast : Bool) (q : Q) :
    iterateSource (step (program p tab)) (test p k fast q (x+2) y false) (rate p fast+2)=
      test p k fast (tab.advance q) x (y+1) false := by
  rw [iterateSource,test,taken]
  change iterateSource _ (test p k fast q (x+1) y true) (rate p fast+1)=_
  rw [iterateSource,test,taken]
  exact credits tab (k:=k) (x:=x) (y:=y) (fast:=fast) (q:=q) (p:=p) ⟨0,rate_pos _ _⟩

theorem pairs (k x y count : Nat) (fast : Bool) (q : Q) :
    iterateSource (step (program p tab)) (test p k fast q (x+2*count) y false)
      ((rate p fast+2)*count)=
    test p k fast (iterateSource tab.advance q count) x (y+count) false := by
  induction count generalizing q y with
  | zero => simp [iterateSource]
  | succ count ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.mul_succ,Nat.add_comm _ (rate p fast+2),
      then_more,pair,ih,iterateSource,show y+1+count=y+(count+1) by omega]

def turned (tab : Table Q) (q : Q) (pairs : Nat) := iterateSource tab.advance q pairs

theorem pass_source (k y : Nat) (fast : Bool) (q : Q) :
    iterateSource (step (program p tab)) (test p k fast q (2*(y+1)) 0 false)
      ((rate p fast+2)*(y+1)+1)=
    test p (k+1) (tab.choose (turned tab q (y+1))) (turned tab q (y+1))
      (rate p fast*(y+1)) 0 false := by
  have e := pairs (p:=p) tab k 0 0 (y+1) fast q
  rw [Nat.zero_add,Nat.zero_add] at e
  rw [then_more,e,iterateSource,test,empty,iterateSource]
  simp only [Nat.succ_ne_zero,decide_false,miss,Bool.false_eq_true,if_false,changeSide,
    test,turned,swap_side,Nat.mul_zero,decide_true]

theorem At.spent (a : At p m n k u x 0 z) : At p m n k u 0 x z := by
  obtain ⟨d,h,b⟩ := a.mass
  exact ⟨a.row,a.fit,a.limit,a.grows,d,h,by omega⟩

theorem At.pass (a : At p m n k u (2*(y+1)) 0 z) (fast : Bool) :
    At p m n (k+1) (lift u fast) (rate p fast*(y+1)) 0 z ∧
    scan p m k u 0<scan p m (k+1) (lift u fast) 0 ∧
    ∀ t, scan p m k u 0≤t → t<scan p m (k+1) (lift u fast) 0 →
      ¬Halve.alarm.fires (run z t) := by
  obtain ⟨b,f⟩ := a.spent.turn fast
  have l : scan p m k u 0≤scan p m k u (2*(y+1)) := by
    simp only [scan,Halve.tick,Halve.point,Nat.mul_zero];omega
  refine ⟨a.spent.next fast,by omega,?_⟩
  intro t d e
  by_cases g : scan p m k u (2*(y+1))≤t
  · exact f _ g e
  rw [a.spent.closed] at g
  exact a.early _ d (by omega)

/-- Complete end-to-end transfer. The receiving register is the
new active register. The next rate depends on the actual number of
pairs completed, via the controller in the machine state. -/
theorem reload (a : At p m n k u (2*(y+1)) 0 z) (fast : Bool) (q : Q) :
    let s := test p k fast q (2*(y+1)) 0 false
    let t := scan p m k u 0
    let t' := scan p m (k+1) (lift u fast) 0
    let j := (rate p fast+2)*(y+1)+1
    Rel p Q s (run z t) ∧
    Rel p Q (iterateSource (step (program p tab)) s j) (run z t') ∧
    t<t' ∧ ∀ r, t≤r → r<t' → ¬Halve.alarm.fires (run z r) := by
  dsimp only
  rw [pass_source]
  obtain ⟨b,d,e⟩ := a.pass fast
  exact ⟨.test a,.test b,d,e⟩

end Rule30.Two.Scale
