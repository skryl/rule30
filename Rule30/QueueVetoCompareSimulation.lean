import Rule30.QueueVetoCompareSnapshot

namespace Rule30.QueueVeto.Compare.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare.Focus.Path (state live successor)
open Queue.Binary (State parse)
open Pulse (Word)
open Bobbin (program rate speed)
open Watched (alarm)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A reusable relation with all intermediate launches and
unobserved initialization. The detector itself only inspects 0,1. -/

def Rel (s : CTS.Config program) (z : Row) :=
  ∃ (b : Board) (w : Word) (i : Nat), b.Witness w ∧ live program w i ∧
    s=current w i ∧ z=run b.row (startAt w i) ∧ b.Snapshot w i z

variable {b : Board} {w : Word} {i : Nat} {s : CTS.Config program} {z : Row}

theorem Witness.relate (g : b.Witness w) (h : live program w i) :
    Rel (current w i) (run b.row (startAt w i)) :=
  ⟨b,w,i,g,h,rfl,rfl,b.snapshot h⟩

theorem Witness.within (g : b.Witness w) (h : live program w i) (q : b.good=true) :
    startAt w i<b.due := by
  obtain ⟨j,p,r,l⟩ := g.deadline q
  have a := started w i
  rcases Nat.lt_trichotomy i j with e|e|e
  · have := b.orderedAt p e
    omega
  · rw [e]
    exact Nat.lt_of_le_of_lt (started w j) l
  exact (h _ e r).elim

theorem ends (r : Rel s z) (d : CTS.halted s) : alarm.eventually z := by
  obtain ⟨c,x,j,g,h,e,f,_⟩ := r
  rw [e] at d
  have q := g.sound _ d
  refine ⟨c.due-startAt x j,?_⟩
  rw [f,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (g.within h q))]
  exact (c.report q).1

theorem progresses (r : Rel s z) (d : ¬CTS.halted s) :
    ∃ k : Nat, 0<k ∧ Rel (CTS.next s) (run z k) ∧
      ∀ t, t<k → ¬alarm.fires (run z t) := by
  obtain ⟨c,x,j,g,h,e,f,_⟩ := r
  rw [e] at d
  have p : live program x (j+1) := by
    intro i a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|l
    · exact d
    exact h i l
  have v : startAt x j<startAt x (j+1) := by
    have := Nat.lt_of_le_of_lt (started x j) (c.orderedAt p (Nat.lt_succ_self _))
    rwa [show startAt x (j+1)=commandAt x (j+1) from if_neg (by omega)]
  refine ⟨startAt x (j+1)-startAt x j,by omega,?_,?_⟩
  · rw [e,f,←run_add,Nat.add_sub_of_le (Nat.le_of_lt v)]
    have t := g.relate p
    rw [current,successor] at t
    exact t
  intro t a m
  rw [f,←run_add] at m
  cases q : c.good
  · exact c.never q _ m
  have := g.within p q
  exact c.noPremature _ (by omega) m

def simulation : Simulation (@CTS.next program) CTS.halted alarm :=
  ⟨Rel,ends,progresses⟩

theorem Witness.begins (g : b.Witness w) :
    simulation.Rel (CTS.initial program w) b.row :=
  g.relate (i:=0) (fun _ r => (Nat.not_lt_zero _ r).elim)

end Rule30.QueueVeto.Compare.Board
