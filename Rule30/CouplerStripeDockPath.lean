import Rule30.CouplerStripeDockProgram

/-! The first changed cell travels at speed one across every
downstream count, including after an unbounded number of idle turns. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Path (x y : Row) (m : Nat) := ∀t≤clock (steps m),
  (∀j : Int,↑t-1≤j → j<↑(pin m)-↑t → run x t j=run y t j) ∧
  run x t (↑(pin m)-↑t)≠run y t (↑(pin m)-↑t)

private theorem through {x y : Row} (t : Nat) (i : Int)
    (h : ∀j,i-↑t≤j → j≤i+↑t → x j=y j) :
    run x t i=run y t i := by
  have e : Match x y (i-↑t) (1+2*t) := fun j l u => h j l (by omega)
  have a := Stripe.cone (m:=1) (t:=t) e _ (Int.le_refl _) (by omega)
  rw [ray,offset,ray,offset,Int.sub_add_cancel] at a
  exact a

theorem path {x y : Row} {m : Nat} {b c : Bool} (w : Prepared x m) (e : Prepared y m)
    (p : Countdown x m b) (q : Countdown y m c) (d : b≠c) : Path x y m := by
  intro t l
  have a (j : Int) (z : ↑t-1≤j) (u : j<↑(pin m)-↑t) : run x t j=run y t j :=
    through t j fun i h g => (w i (by omega) (by omega)).trans (e i (by omega) (by omega)).symm
  refine ⟨a,fun s => d ?_⟩
  have g := (p.tests _ (Nat.le_refl _)).2
  have h := (q.tests _ (Nat.le_refl _)).2
  let T := clock (steps m)
  have f : 2*T≤pin m := by unfold T steps clock;rw [Splice.position];omega
  have r : run (run x t) (T-t) (↑(pin m)-↑T)=run (run y t) (T-t) (↑(pin m)-↑T) := by
    apply through
    intro i u v
    by_cases k : i=↑(pin m)-↑t
    · rwa [k]
    exact a i (by omega) (by omega)
  rw [←run_add,←run_add,show t+(T-t)=T by omega] at r
  exact g.symm.trans (r.trans h)

theorem transmitted {m N : Nat} (v : Period (true,false) m N) (q : Nat) :
    let s := shift N q
    Path (current (field (quiet (true,false)) m) s)
      (current (field (emit (true,false) (N*q)) m) s) m := by
  have a := always (true,false) m (turn N q) (Nat.le_add_right _ _)
  have e := wait (m:=m) (marked (true,false) (N*q))
  have h : Ready (field (emit (true,false) (N*q)) m) (true,false) m (turn N q) := by
    rw [timing]
    exact e
  have c := (triggered v q).count q (Nat.le_refl _)
  rw [reply,if_pos rfl] at c
  exact path (a.returns v q (Nat.le_refl _)) (h.returns v q (Nat.le_refl _))
    (defaults v q) c (by decide)

end Rule30.WriteChain.Dock
