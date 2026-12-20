import Rule30.TrackSpoolCrossRun
import Rule30.TrackSpoolLine
import Rule30.TrackSpoolSingle

/-!
At any depth a single cold input may occur at any position on the
mixed tape. The final phase computed by the physical pass then has
an exact meaning. Phase zero is equivalent to eventual exhaustion.
The restriction to at most one cold symbol matters.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2300000

theorem stateAt (d k : Nat) (l : k≤d+1) (bs : Word) :
    machine.state (true,Depth.word d 0 bs) k=(true,Depth.word d k bs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Weave.Machine.state,ih (by omega),Weave.Machine.turn]
    exact Depth.walk d k (by omega) bs

theorem hotBlock (d m : Nat) :
    Depth.word d (d+1) (Lanes.ones m)=letters (Depth.maximum d*m) := by
  induction m with
  | zero => rw [Nat.mul_zero];rfl
  | succ m ih =>
    rw [show Lanes.ones (m+1)=true::Lanes.ones m from rfl,Depth.word,List.flatMap_cons,
      ←Depth.word,ih,Depth.piece,if_pos rfl,←Depth.maximum,Line.extend,Nat.mul_succ,
      Nat.add_comm (Depth.maximum d)]

theorem lastWord (d a b : Nat) :
    Depth.word d (d+1) (Lanes.marked a b false)=
      letters (Depth.maximum d*a)++(false::letters (Depth.maximum d*b)) := by
  rw [Lanes.marked,Depth.word,List.flatMap_append,List.flatMap_cons,←Depth.word,←Depth.word,
    hotBlock,hotBlock,Depth.piece,if_neg (by decide),Depth.coldLast]
  rfl

theorem classified (d a b : Nat) (v : Bool) :
    Halts CTS.next CTS.halted (Depth.source d (Lanes.marked a b v)) ↔ v=false := by
  change Weave.Stops machine.compile (true,Depth.word d 0 (Lanes.marked a b v)) ↔ _
  rw [Track.shifted _ _ (d+1),stateAt d _ (Nat.le_refl _)]
  cases v
  · rw [lastWord]
    exact iff_of_true (Lanes.loss _ _) rfl
  rw [Lanes.whole,hotBlock]
  have pos : 0<Depth.maximum d*(a+b+1) :=
    Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [h]
  have g := Lanes.growing m
  rw [Lanes.source,Lanes.pure] at g
  exact iff_of_false g (by decide)

def Admissible (bs : Word) := bs≠[] ∧ bs.count false≤1

theorem located {bs : Word} (h : Admissible bs) :
    ∃ a b v,bs=Lanes.marked a b v := by
  obtain ⟨p,l⟩ := h
  have all (w : Word) (a : w.count false=0) : w=Lanes.ones w.length := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      cases c
      · simp at a
      have g := ih (by simpa using a)
      exact congrArg (List.cons true) g
  induction bs with
  | nil => contradiction
  | cons c w ih =>
    cases c
    · have t : w.count false=0 := by rw [List.count_cons_self] at l;omega
      exact ⟨0,w.length,false,congrArg (List.cons false) (all w t)⟩
    by_cases a : w=[]
    · subst w;exact ⟨0,0,true,rfl⟩
    obtain ⟨i,j,v,rfl⟩ := ih a (by simpa using l)
    exact ⟨i+1,j,v,rfl⟩

theorem detects (d : Nat) {bs : Word} (h : Admissible bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ bs.count false%2=1 := by
  obtain ⟨i,j,v,rfl⟩ := located h
  rw [classified]
  cases v <;> simp [Lanes.marked,Lanes.ones,List.count_append,List.count_replicate]

end Rule30.TrackSpool.Cross
