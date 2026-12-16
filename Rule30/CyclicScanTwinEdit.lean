import Rule30.CyclicScanTwinPeriod

/-! At any completed round a simultaneous two-cell edit restarts the
live law with exactly the original control suffix. Either cell can also be
edited alone. The finite program can return any prepared western target. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
set_option Elab.async false

variable {p : Code} {x y : Row} {n k : Nat} {z : Bits}

theorem Station.left (h : Station x y z) (w : Row) (l : LeftEq y w) : Station x w z :=
  ⟨h.1.trans l,h.2⟩

theorem Station.change (h : Station x y z) (u : Bits) :
    Station (Trio.pins x u.1 u.2 true) y u := by
  refine ⟨?_,h.2.set u.1 u.2 true⟩
  intro i l
  rw [Trio.pins,edit,edit,edit,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact h.1 _ l

theorem Station.high (h : Station x y z) (b : Bool) :
    Station (edit x 10 b) y (b,z.2) := by
  have g := h.change (b,z.2)
  obtain ⟨_,m,l,_⟩ := h.2.atCells
  have e : Trio.pins x b z.2 true=edit x 10 b := by
    funext i
    by_cases a : i=6
    · subst i;simp [Trio.pins,edit,m]
    by_cases c : i=0
    · subst i;simp [Trio.pins,edit,l]
    simp [Trio.pins,edit,Ne.symm a,Ne.symm c]
  change Station (Trio.pins x b z.2 true) y _ at g
  rwa [e] at g

theorem Station.low (h : Station x y z) (b : Bool) :
    Station (edit x 6 b) y (z.1,b) := by
  have g := h.change (z.1,b)
  obtain ⟨m,_,l,_⟩ := h.2.atCells
  have e : Trio.pins x z.1 b true=edit x 6 b := by
    funext i
    by_cases a : i=10
    · subst i;simp [Trio.pins,edit,m]
    by_cases c : i=0
    · subst i;simp [Trio.pins,edit,l]
    simp [Trio.pins,edit,Ne.symm a,Ne.symm c]
  change Station (Trio.pins x z.1 b true) y _ at g
  rwa [e] at g

def modify (x : Row) (n : Nat) (u : Bits) :=
  edit (edit (run x (157*n)) (site n+10) u.1) (site n+6) u.2

theorem intervention (h : Station (atRound x n) y z) (u : Bits) :
    Station (view (modify x n u) (site n)) y u := by
  have g := (h.high u.1).low u.2
  have e : view (modify x n u) (site n)=edit (edit (atRound x n) 10 u.1) 6 u.2 := by
    funext i
    simp [modify,atRound,after,view,edit]
  rw [e]
  exact g

theorem resume (p : Code) (z u : Bits) (e : Row) (n k : Nat) :
    let r := modify (seed p z e) n u
    let j := site (n+k)
    run r (157*k) (j+10)=(eval p n u k).1 ∧ run r (157*k) (j+6)=(eval p n u k).2 ∧
      LeftEq (view (run r (157*k)) j) (stock p (n+k)) := by
  have h := (intervention (all p z e n) u).follow k
  have w (r : Row) : atRound (view r (site n)) k=view (run r (157*k)) (site (n+k)) := by
    funext i
    rw [atRound,after,view_run,view,view,view,site,site,site]
    congr 1
    omega
  rw [w] at h
  exact ⟨h.2.atCells.1,h.2.atCells.2.1,h.1⟩

theorem Station.finite (h : Station x (stack p n y k) z) :
    Station (atRound x k) y (eval p n z k) := by
  have shift (p : Code) (n : Nat) (z : Bits) (k : Nat) :
      eval p n z (k+1)=eval p (n+1) (p n z) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [eval,ih,eval,show n+(k+1)=n+1+k by omega]
  induction k generalizing x n z with
  | zero => rw [atZero];exact h
  | succ k ih =>
    rw [stack] at h
    rw [shift,show k+1=1+k by omega,atAdd]
    exact ih (Station.step (p:=p) (n:=n) h)

end Rule30.CyclicScan.Twin
