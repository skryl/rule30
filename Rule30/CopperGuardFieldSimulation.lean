import Rule30.CopperGuardFieldEncoding
import Rule30.CopperGuardFieldCarrier
/-!
Actual positive durations and moving source parses in the
simulation relation. Every launch has its sole source address
and tape. The fixed pair of alarm cells needs neither.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open Queue.Flare.Focus.Path (successor)

def Genuine (x y : Word) (i : Nat) (z : Row) :=
  let c := board x y
  Queue.Binary.State c (current x y i) (launch x y i) ∧
    (∀ j v, Reads x y i j v ↔ i=j ∧ v=tape x y i) ∧
    ∀ j : Int, c.row (launch x y i) j=z (j-(rig x.length y.length).station+↑(date x y i))

def Rel (s : CTS.Config source) (z : Row) :=
  ∃ x y i, Access x y i ∧ s=current x y i ∧
    z=run (row x y) (date x y i) ∧ Genuine x y i z

theorem related (x y : Word) (i : Nat) (h : Access x y i) :
    Rel (current x y i) (run (row x y) (date x y i)) := by
  obtain ⟨q,e,g⟩ := Queue.Binary.reaches (c:=board x y) rfl h
  exact ⟨x,y,i,h,rfl,rfl,⟨i,q,e,g⟩,parsed x y i h,physical x y i⟩

theorem nextLive (x y : Word) (i : Nat) (l : Access x y i)
    (h : ¬CTS.halted (current x y i)) : Access x y (i+1) := by
  intro j g
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with rfl|u
  · exact h
  exact l _ u

theorem ends {s : CTS.Config source} {z : Row} (rel : Rel s z) (h : CTS.halted s) :
    Watched.alarm.eventually z := by
  obtain ⟨x,y,i,l,p,q,_⟩ := rel
  rw [p] at h
  change tape x y i=[] at h
  have b := (timing x y i).mp h
  have a := within x y i l b.1
  refine ⟨(rig x.length y.length).due-date x y i,?_⟩
  rw [q,←run_add,Nat.add_sub_of_le (Nat.le_of_lt a)]
  exact (report x y b.1).1

theorem advances {s : CTS.Config source} {z : Row} (rel : Rel s z) (h : ¬CTS.halted s) :
    ∃ k : Nat, 0<k ∧ Rel (CTS.next s) (run z k) ∧
      (∀ j, j<k → ¬Watched.alarm.fires (run z j)) := by
  obtain ⟨x,y,i,l,p,q,_⟩ := rel
  rw [p] at h
  have a := nextLive x y i l h
  obtain ⟨_,_,j,g,_,e,_⟩ := advance x y i a
  have d : date x y i+(rig x.length y.length).stride*j=date x y (i+1) := by
    change (rig x.length y.length).stride*launch x y i+_=
      (rig x.length y.length).stride*launch x y (i+1)
    rw [←Nat.mul_add,e]
  refine ⟨_,Nat.mul_pos (rig x.length y.length).positive g,?_,?_⟩
  · have r := related x y (i+1) a
    rw [q,p,←run_add,d]
    rw [current,successor] at r
    exact r
  intro t u b
  rw [q,←run_add] at b
  by_cases v : true∈x
  · exact quiet x y v _ b
  have f := within x y _ a v
  exact (report x y v).2 _ (by omega) b

def simulation : Simulation (@CTS.next source) CTS.halted Watched.alarm where
  Rel := Rel
  finish := ends
  advance := advances

theorem begins (x y : Word) : simulation.Rel (start x y) (encoding.row (pack x y)) := by
  have h : date x y 0=0 := by
    change (rig x.length y.length).stride*launch x y 0=0
    rw [show launch x y 0=0 from Nat.sub_self _,Nat.mul_zero]
  have r := related x y 0 (by intro _ l;omega)
  rw [h,run] at r
  rw [installed]
  exact r

theorem correct (x y : Word) :
    Halts CTS.next CTS.halted (start x y) ↔ Watched.alarm.eventually (encoding.row (pack x y)) :=
  simulation.correct (begins x y)

end Rule30.Copper.GuardField
