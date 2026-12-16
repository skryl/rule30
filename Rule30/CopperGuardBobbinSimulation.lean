import Rule30.CopperGuardBobbinFinish

/-!
The simulation relation includes the actual moving row, unique
whole-tape parse and command index. Halting means the ordinary
empty Bobbin tape. On the nonempty arm the relation follows each
command, with the unique duration given by the physical parser.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open Queue.Flare.Focus.Path (successor)
open GuardThread (Rail)
open Queue.Binary (parse)

def Genuine (w : Word) (i : Nat) (x : Row) :=
  let c := board w
  let u := tape w i
  Queue.Binary.State c (current w i) (stamp w i) ∧
    (∀ j v, Reads w i j v ↔ i=j ∧ v=u) ∧
    ∀ j : Int, c.row (stamp w i) j=x (j-(rig w.length).station+↑(tickAt w i))

def Rel (s : CTS.Config source) (x : Row) :=
  ∃ w i, live source (code w) i ∧ s=current w i ∧
    x=run (row w) (tickAt w i) ∧ Genuine w i x

theorem related (w : Word) (i : Nat) (h : live source (code w) i) :
    Rel (current w i) (run (row w) (tickAt w i)) := by
  obtain ⟨q,e,b⟩ := Queue.Binary.reaches (c:=board w) rfl h
  exact ⟨w,i,h,rfl,rfl,⟨i,q,e,b⟩,parsed w i h,physical w i⟩

theorem within (w : Word) (i : Nat) (a : live source (code w) i) (h : true∉w) :
    tickAt w i<(rig w.length).due := by
  have b := ((ready w i).mp a).resolve_left h
  rcases Nat.eq_or_lt_of_le b with rfl|l
  · exact beforeAlarm w h
  exact Nat.lt_trans (earlier w (early w _ (Nat.le_refl _)) l) (beforeAlarm w h)

theorem nextLive (w : Word) (i : Nat) (a : live source (code w) i)
    (h : ¬CTS.halted (current w i)) : live source (code w) (i+1) := by
  intro j l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|l
  · exact h
  exact a _ l

theorem ends {s : CTS.Config source} {x : Row} (rel : Rel s x) (h : CTS.halted s) :
    Watched.alarm.eventually x := by
    obtain ⟨w,i,l,p,q,_⟩ := rel
    rw [p] at h
    change line source (code w) i=[] at h
    have b := (timing w i).mp h
    have a := within w i l b.1
    refine ⟨(rig w.length).due-tickAt w i,?_⟩
    rw [q,←run_add,Nat.add_sub_of_le (Nat.le_of_lt a)]
    exact (report w b.1).1
theorem advances {s : CTS.Config source} {x : Row} (rel : Rel s x) (h : ¬CTS.halted s) :
    ∃ k : Nat, 0<k ∧ Rel (CTS.next s) (run x k) ∧
      (∀ j, j<k → ¬Watched.alarm.fires (run x j)) := by
    obtain ⟨w,i,l,p,q,_⟩ := rel
    rw [p] at h
    have a := nextLive w i l h
    obtain ⟨_,_,j,g,_,e,_⟩ := advance w i a
    have d : tickAt w i+(rig w.length).stride*j=tickAt w (i+1) := by
      change (rig w.length).stride*stamp w i+_=(rig w.length).stride*stamp w (i+1)
      rw [←Nat.mul_add,e]
    refine ⟨_,Nat.mul_pos (rig w.length).positive g,?_,?_⟩
    · have r := related w (i+1) a
      rw [q,p,←run_add,d]
      rw [current,successor] at r
      exact r
    intro t u z
    rw [q,←run_add] at z
    by_cases b : true∈w
    · exact quietForever w b _ z
    have f := within w _ a b
    exact (report w b).2 _ (by omega) z

def simulation : Simulation (@CTS.next source) CTS.halted Watched.alarm where
  Rel := Rel
  finish := ends
  advance := advances

theorem begins (w : Word) : simulation.Rel (start w) (encoding.row w) := by
  have h : tickAt w 0=0 := by
    change (rig w.length).stride*stamp w 0=0
    rw [show stamp w 0=0 from Nat.sub_self _,Nat.mul_zero]
  have r := related w 0 (by intro _ l;omega)
  rw [h,run] at r
  rw [installed]
  exact r

theorem correct (w : Word) :
    Halts CTS.next CTS.halted (start w) ↔ Watched.alarm.eventually (encoding.row w) :=
  simulation.correct (begins w)

end Rule30.Copper.GuardBobbin
