import Rule30.CompassBellCrestRelaySimulation

/-!
A passive observer can recover the original word and elapsed time
from a live orbit. An isolated upper one moves to the right, and
until the last possible report its other edge moves left. This
marker plays no role in positive detection or in permanent silence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Pulse (Word)

theorem geometry (n : Nat) :
    capAt n=123+286*↑n ∧ endAt n=1443+1606*↑n := by
  unfold endAt;have := (interval n).2;omega

def End (x : Row) (r : Int) := x r=true ∧ ∀ j>r,x j=false

variable {x y : Row} {r p : Int} {w v : Word} {t u : Nat}

theorem End.unique (h : End x r) (g : End x p) : r=p := by
  rcases Int.lt_trichotomy r p with a|a|a
  · exact False.elim (Bool.false_ne_true ((h.2 _ a).symm.trans g.1))
  · exact a
  exact False.elim (Bool.false_ne_true ((g.2 _ a).symm.trans h.1))

theorem End.moves (h : End x r) (t : Nat) : End (run x t) (r+↑t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    constructor
    · rw [run,step,show r+↑(t+1:Nat)-1=r+↑t by omega,
        ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro j l
    rw [run,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem marker (w : Word) : End (board w) (endAt (size w)) := by
  have := geometry (size w)
  refine ⟨by rw [upper _ _ (by omega),decide_eq_true rfl],?_⟩
  intro j l
  rw [upper _ _ (by omega),decide_eq_false (by omega)]

theorem left (j : Int) (lo : capAt (size w)+8+↑t≤j) (hi : j≤endAt (size w)-↑t) :
    run (board w) t j=decide (j=endAt (size w)-↑t) := by
  let y : Row := fun i => decide (i=endAt (size w))
  have a : Center.Edge y (endAt (size w)) :=
    ⟨decide_eq_true rfl,fun i g => decide_eq_false (by omega)⟩
  have e : run (board w) t j=run y t j :=
    light_cone (fun i l _ => upper _ _ (by omega))
  rw [e]
  rcases (show j<endAt (size w)-↑t ∨ j=endAt (size w)-↑t by omega) with d|d
  · rw [(a.after t).2 _ d,decide_eq_false (by omega)]
  rw [d,(a.after t).1,decide_eq_true rfl]

theorem separation (h : run (board w) t=run (board v) u) :
    endAt (size w)+↑t=endAt (size v)+↑u := by
  have a := (marker w).moves t
  rw [h] at a
  exact a.unique ((marker v).moves u)

theorem late (h : run (board w) t=run (board v) u) (e : size w<size v) :
    40+572*size w<t := by
  have q := separation h
  have := geometry (size w)
  have := geometry (size v)
  by_cases l : 40+572*size w<t
  · exact l
  let j := endAt (size w)-↑t
  have a := left (w:=w) (t:=t) j (by unfold j;omega) (by unfold j;omega)
  have b := left (w:=v) (t:=u) j (by unfold j;omega) (by unfold j;omega)
  rw [h,b,decide_eq_false (by unfold j;omega),decide_eq_true rfl] at a
  contradiction

private theorem undo (a : End x r) (b : End y r) (h : step x=step y) : x=y := by
  have f (k : Nat) : x (r-↑k)=y (r-↑k) ∧ x (r-↑k+1)=y (r-↑k+1) := by
    induction k with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero,a.1,b.1,a.2 _ (by omega),b.2 _ (by omega)]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      have v := congrFun h (r-↑k)
      rw [step,step,ih.1,ih.2] at v
      rw [show r-↑(k+1:Nat)=r-↑k-1 by omega,Int.sub_add_cancel]
      exact ⟨(show ∀ p q b c, localRule p b c=localRule q b c → p=q by decide) _ _ _ _ v,ih.1⟩
  funext j
  by_cases l : r<j
  · rw [a.2 _ l,b.2 _ l]
  have g := (f (r-j).toNat).1
  rwa [show r-↑(r-j).toNat=j by omega] at g

theorem back (a : End x r) (b : End y r) (h : run x t=run y t) : x=y := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (undo (a.moves t) (b.moves t) h)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
