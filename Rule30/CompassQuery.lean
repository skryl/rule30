import Rule30.CompassSplice

/-!
A delayed comparison consumes a count at any command boundary.
The count may have an arbitrary suffix beyond its certified head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler
open Motion (Tape Left)

def ask (d : Bool) (q : Nat) (w : Tape) : Tape
  | 0 => !d
  | n+1 => signals d q (arm w) (n+2) 0

variable {d : Bool} {q c : Nat} {w : Tape} {x : Row}

theorem ask.read (h : Ready c (ask d q w) x) : x (-1)=(!d) := h.2.head

theorem Ready.mirror (h : Ready c (ask d q w) x) (t : Nat) (j : Int) (lo : -1≤j) :
    frame x t j=frame (installed x d) t j := by
  apply Ruler.same (a:= -1) _ _ _ lo
  intro k hk
  by_cases lt : k<0
  · rw [show k= -1 by omega,ask.read h,(install h.1 d).command]
  rw [installed,if_neg lt]

theorem Ready.inputs (h : Ready c (ask d q w) x) (lo : 9*q+3≤c) :
    let t := delay q
    run x t (↑t-1)=d ∧ run x t t=false ∧ run x t (↑t+1)=high q c ∧
    run x (t+1) t=answer d q c := by
  have ⟨a,b,r,e⟩ := (install h.1 d).probe q lo
  have u := h.mirror (delay q) (-1) (by decide)
  have v := h.mirror (delay q) 0 (by decide)
  have m := h.mirror (delay q) 1 (by decide)
  have g := h.mirror (start q) (-1) (by decide)
  rw [frame,show (-1:Int)+↑(delay q)=↑(delay q)-1 by omega] at u
  rw [frame,Int.zero_add] at v
  rw [frame,Int.add_comm] at m
  rw [frame,show (-1:Int)+↑(start q)=↑(delay q) by unfold start;omega] at g
  exact ⟨u.trans a,v.trans b,m.trans r,g.trans e⟩

theorem Ready.send (h : Ready c (ask d q w) x) (lo : 9*q+3≤c) (t : Nat) (le : t≤start q)
    (n : Nat) :
    frame x t (-2-n)=signals d q (arm w) (n+2) t := by
  induction t generalizing n with
  | zero =>
    rw [origin,show (-2:Int)-n= -1-↑(n+1:Nat) by omega,h.2,ask]
  | succ t ih =>
    have prev (m : Nat) :
        frame x t (-↑m)=signals d q (arm w) m t := by
      match m with
      | 0 =>
        rw [Int.natCast_zero,Int.neg_zero,h.mirror _ _ (by decide),
          (install h.1 d).common q lo _ (by unfold start delay at le;omega) _ (by decide)
          (by decide),signals]
        simp
      | 1 =>
        rw [Int.natCast_one,h.mirror _ _ (by decide),
          (install h.1 d).common q lo _ (by unfold start delay at le;omega) _ (by decide)
          (by decide),signals]
        simp
      | m+2 =>
        rw [show -↑(m+2:Nat)=(-2:Int)-m by omega]
        exact ih (by omega) m
    rw [add,tick,ih (by omega),show (-2:Int)-n+1= -↑(n+1:Nat) by omega,
      show (-2:Int)-n+2= -↑n by omega,prev,prev]
    conv => rhs;rw [signals,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [signals]

theorem Ready.atLatch (h : Ready c (ask d q w) x) (lo : 9*q+3≤c) :
    Left (run x (start q)) (latch q-1) (arm w) := by
  intro n
  have e := h.send lo (start q) (Nat.le_refl _) n
  rw [frame,signals,Dispatch.makeColumn.end_at,
      show (-2:Int)-n+↑(start q)=latch q-1-n by unfold latch;omega] at e
  exact e

theorem Ready.query (h : Ready c (ask d q w) x) (lo : 9*q+3≤c) :
    Ready (answer d q c).toNat w (arrive q x) := by
  have u := boot (h.atLatch lo)
  have r : run x (start q) (latch q)=answer d q c := by
    rw [show latch q=↑(delay q) by unfold latch start;omega]
    exact (h.inputs lo).2.2.2
  rw [r,resumed,← run_add,show latch q-149=anchor q by unfold latch anchor;omega] at u
  exact u

end Rule30.Rotor.Front.Pair.Compass.Port
