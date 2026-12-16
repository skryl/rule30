import Rule30.CopperGuardDuetSnapshot

/-!
A common simulation relation for all installations of one
program. The first transition includes initialization. The
underlying command state is unique at every live launch.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Watched (alarm)

def Rel (p : CTS.Program) (s : CTS.Config p) (z : Row) :=
  ∃ (d : Board) (w : Word) (i : Nat) (e : d.program=p),
    d.Witness w ∧ live d.program w i ∧ s=e ▸ d.current w i ∧
      z=run d.row (d.startAt w i) ∧ d.Snapshot w i z

variable {b} {w : Word} {i : Nat}
variable {p : CTS.Program} {s : CTS.Config p} {z : Row}

theorem Witness.relate (g : b.Witness w) (h : live b.program w i) :
    Rel b.program (b.current w i) (run b.row (b.startAt w i)) :=
  ⟨b,w,i,rfl,g,h,rfl,rfl,b.snapshot h⟩

theorem ends (r : Rel p s z) (d : CTS.halted s) : alarm.eventually z := by
  obtain ⟨c,x,j,rfl,g,h,rfl,rfl,_⟩ := r
  have q := g.sound j d
  refine ⟨c.due-c.startAt x j,?_⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (g.within h q))]
  exact (c.report q).1

theorem progresses (r : Rel p s z) (d : ¬CTS.halted s) :
    ∃ k : Nat, 0<k ∧ Rel p (CTS.next s) (run z k) ∧
      ∀ t, t<k → ¬alarm.fires (run z t) := by
  obtain ⟨c,x,j,rfl,g,h,rfl,rfl,_⟩ := r
  have a : live c.program x (j+1) := by
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
    · exact d
    exact h i u
  have v : c.startAt x j<c.startAt x (j+1) := by
    have := Nat.lt_of_le_of_lt (c.started x j) (c.orderedAt a (Nat.lt_succ_self _))
    rwa [show c.startAt x (j+1)=c.commandAt x (j+1) from if_neg (by omega)]
  refine ⟨c.startAt x (j+1)-c.startAt x j,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt v)]
    have t := g.relate a
    rw [current,successor] at t
    exact t
  intro t l m
  rw [←run_add] at m
  cases q : c.good
  · exact c.never q _ m
  have := g.within a q
  exact c.noPremature _ (by omega) m

def simulation (p : CTS.Program) : Simulation (@CTS.next p) CTS.halted alarm :=
  ⟨Rel p,ends,progresses⟩

theorem Witness.begins (g : b.Witness w) :
    (simulation b.program).Rel (CTS.initial b.program w) b.row :=
  g.relate (i:=0) (fun _ r => (Nat.not_lt_zero _ r).elim)

end Rule30.Copper.GuardDuet.Board
