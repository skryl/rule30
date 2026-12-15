import Rule30.CopperGuardReturn
import Rule30.CopperChannel

/-!
A fixed physical column during one write response. Its address and
sampling time depend on the survivors, independent of the output.
All branches agree there up to the decisive tick. The flip theorem
compares an intervened run with a clean one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (Panel limit)
open Copper (lag site flip)

variable (q : Panel) (j : Nat) (u : Word)

def ticks := q.P*delay j u+lag q (limit j u+1)

def column := q.tap (limit j u+1)+↑(ticks q j u)

theorem signal (v : Word) (h : v=flag ∨ ∃ w, v=encode w) :
    run (q.deck j (u++v)) (ticks q j u) (column q j u)=true ↔ v=flag := by
  have e : q.tap (limit j u+1)+↑(lag q (limit j u+1))=site q (limit j u+1) := by
    have a := (q.geometry (limit j u+1)).2.1
    unfold lag site;omega
  rw [column,←Ruler.frame,ticks,Ruler.add,Ruler.frame,e]
  exact (channel q j u v h).2

theorem common (v w : Word) (t : Nat) (h : t<ticks q j u) :
    run (q.deck j (u++v)) t (column q j u)=run (q.deck j (u++w)) t (column q j u) := by
  apply light_cone
  intro i l _
  have a : q.tap (limit j u+1)<i := by unfold column at l;omega
  exact (Siren.preservedBand q _ _ _ _ _ (Queue.twice v).symm i a).trans
    (Siren.preservedBand q _ _ _ _ _ (Queue.twice w).symm i a).symm

theorem flipAlong (x : Row) (t : Nat) (a : t≤ticks q j u) :
    let y := flip (run x t) (q.tap (limit j u+1)+↑t)
    run y (ticks q j u-t) (column q j u)=(!run x (ticks q j u) (column q j u)) := by
  intro y
  have h : Rightmost y (run x t) (q.tap (limit j u+1)+↑t) := by
    constructor
    · simp [y,Copper.flip]
    intro i l
    rw [show y i=run x t i by unfold y Copper.flip;rw [if_neg (by omega)]]
  have b := (h.after (ticks q j u-t)).1
  rw [←run_add,Nat.add_sub_of_le a,
    show q.tap (limit j u+1)+↑t+↑(ticks q j u-t)=column q j u by unfold column;omega] at b
  exact Bool.eq_not_of_ne b

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
