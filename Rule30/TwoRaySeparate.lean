import Rule30.TwoRayShort

/-!
The two starting cells at the left of a short record never recur
at that edge. Hence distinct valid starting records lie on disjoint
moving orbits, even if their observation dates are chosen independently.
-/
namespace Rule30.Two.Ray.Field
open Ruler
open Stored (input)

theorem same_left {x : Row} {i j : Int} (p : Center.Edge x i) (q : Center.Edge x j) : i=j := by
  rcases Int.lt_trichotomy i j with a|a|a
  · exact False.elim (Bool.noConfusion (p.1.symm.trans (q.2 _ a)))
  · exact a
  exact False.elim (Bool.noConfusion (q.1.symm.trans (p.2 _ a)))

theorem marked {x : Row} {i : Int} (h : Center.Edge x i) (t : Nat) :
    Center.Edge (frame x t) (i-2*t) := by
  constructor
  · rw [frame,show i-2*↑t+↑t=i-↑t by omega]
    exact (h.after _).1
  intro j b
  exact (h.after t).2 (j+t) (by omega)

theorem neighbour {x : Row} {i : Int} (h : Center.Edge x i) (t : Nat) :
    frame x (t+1) (i-2*↑(t+1:Nat)+1)=true := by
  rw [frame,run,Rule30.step,localRule,show i-2*↑(t+1:Nat)+1+↑(t+1:Nat)=i-↑t by omega,
    (h.after _).2 _ (by omega),(h.after _).1]
  rfl

theorem no_return (w v : List Bool) (t : Nat) :
    frame (board w).row (t+1)≠(board v).row := by
  intro e
  have a := marked (edge w) (t+1)
  have b := neighbour (edge w) t
  rw [e] at a b
  rw [same_left a (edge v),isolated] at b
  contradiction

theorem cancel {x y : Row} {t : Nat}
    (a : ∀ j>14, x j=false) (b : ∀ j>14, y j=false) (e : frame x t=frame y t) : x=y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨j,r⟩ := exists_rightmost (r:=14) no (fun i l => (a _ l).trans (b _ l).symm)
  exact (Ruler.front r t).1 (congrFun e _)

theorem Calibrated.earlier {v w : List Bool} (p : Calibrated (board w)) (q : Calibrated (board v))
    {t u : Nat} (e : frame (board w).row t=frame (board v).row u) : t≤u := by
  apply Nat.le_of_not_gt
  intro d
  obtain ⟨k,g⟩ : ∃ k, t=k+1+u := ⟨t-1-u,by omega⟩
  rw [g,add] at e
  exact no_return w v k (cancel (p.after (k+1)).empty q.empty e)

theorem separate {w v : List Bool} (p : Calibrated (board w)) (q : Calibrated (board v))
    {t u : Nat} (e : frame (board w).row t=frame (board v).row u) :
    t=u ∧ board w=board v := by
  have a := Nat.le_antisymm (p.earlier q e) (q.earlier p e.symm)
  subst u
  have b := cancel p.empty q.empty e
  have c := edge w
  rw [b] at c
  have d := same_left c (edge v)
  unfold left at d
  have k : depth w=depth v := by omega
  exact ⟨rfl,by unfold board at *;dsimp only at b;rw [b,k]⟩

variable {m k : Nat} {p : Table m} {q : Table k} {c : State m} {d : State k} {t u : Nat}

theorem size_unique
    (e : frame (board (input p c)).row t=frame (board (input q d)).row u) : t=u ∧ m=k := by
  obtain ⟨a,b⟩ := separate (start p c).toCalibrated (start q d).toCalibrated e
  exact ⟨a,(start p c).labels.symm.trans ((congrArg Board.labels b).trans (start q d).labels)⟩

theorem Ready.unique {s : Board} {r : Table m} {v : State m}
    (h : Ready s p c) (g : Ready s r v) : p=r ∧ c=v := by
  have l : c.pc=v.pc := h.pc.symm.trans g.pc
  have u (x : Bool) : count c x=count v x := by
    have a := (h.lane x).symm.trans (g.lane x)
    have b (i : Nat) : (i<count c x) ↔ (i<count v x) :=
      decide_eq_decide.mp (congrFun a i)
    have d := b (count c x)
    have e := b (count v x)
    omega
  have d : c.x=v.x := u true
  have e : c.y=v.y := u false
  exact ⟨(ROM.recover h.rom).symm.trans (ROM.recover g.rom),by cases c;cases v;simp_all⟩

theorem disjoint {r : Table m} {v : State m}
    (e : frame (board (input p c)).row t=frame (board (input r v)).row u) :
    t=u ∧ p=r ∧ c=v := by
  obtain ⟨a,b⟩ := separate (start p c).toCalibrated (start r v).toCalibrated e
  have h := start p c
  rw [b] at h
  exact ⟨a,h.unique (start r v)⟩

end Rule30.Two.Ray.Field
