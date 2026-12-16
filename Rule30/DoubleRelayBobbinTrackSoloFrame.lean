import Rule30.DoubleRelayBobbinTrackSoloBank

/-! The end automaton accepts every compiled Weave input at its exact final bit, with no earlier possible acceptance. This also proves that the family of inputs is prefix-free. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace End
open Latch (bank enlarge panel)
open scoped List

theorem raw_block {w : Word} {j : Nat} (e : ∃v,w=Z j++true::v) :
    ∃v,Weave.input w=Weave.input (Z j)++false::v ∧
      8*w.length=8*j+1+v.length := by
  obtain ⟨u,h⟩ := e
  have d : ∃v,Weave.input w=Weave.input (Z j)++false::v := by
    rw [h,Weave.input,List.flatMap_append,List.flatMap_cons]
    exact ⟨_,rfl⟩
  obtain ⟨v,k⟩ := d
  have z := congrArg List.length k
  rw [Weave.length,List.length_append,Weave.length,Z_length,List.length_cons] at z
  exact ⟨_,k,by omega⟩

theorem Code.pass (q : Code) {w : Word} {j : Nat} {b : Bool}
    (e : ∃v,w=Z j++true::v) (l : 8*w.length≤q.limit)
    (d : q.next j=(b,8*w.length-8*j-1)) :
    q.run (head 0) (Weave.input w)=if b then done else head 0 := by
  obtain ⟨v,k,h⟩ := raw_block e
  rw [k,q.append,q.zeros j 0 (by omega),Nat.zero_add]
  have m : q.step (head j) false=.skip (if b then none else some 0) v.length := by
    rw [head,step,d]
    simp only [show 8*w.length-8*j-1=v.length by omega,Nat.min_eq_left (show v.length≤q.limit by omega)]
  rw [run,List.foldl_cons,m,←run,q.skipped]
  cases b <;> rfl

variable {α : Type} (a : Alphabet α) (c : Controller α)
local notation "F" => clock a c

theorem one (s : Sym α) : (F).run (head 0) (Weave.input (block a c s)) =
    if stop s then done else head 0 := by
  apply Code.pass _ (frame_start a c s) (bound a c s)
  change (stop (label a c (index a c s)),8*(block a c (label a c (index a c s))).length-
    8*index a c s-1)=_
  rw [decoded]

theorem marked (v : List α) (b : Bool) :
    (F).run (head 0) (Weave.input (Latch.body a c (mark b v++[.last])))=done := by
  induction v generalizing b with
  | nil =>
    rw [mark,List.nil_append,Latch.body,Alphabet.tape,List.flatMap_singleton]
    exact one a c .last
  | cons x xs ih =>
    have e : mark b (x::xs) = .cell b x::mark false xs := by cases xs <;> rfl
    rw [e,List.cons_append,Latch.body,Alphabet.tape_cons,Weave.input,List.flatMap_append,
      Code.append]
    have z : (F).run (head 0) (Weave.input (block a c (.cell b x)))=head 0 :=
      one a c (.cell b x)
    unfold Weave.input block at z
    rw [z]
    exact ih false

theorem accepted (v : List α) :
    (F).accept (Weave.input (Latch.input a c v)) := by
  rw [Code.accept,Latch.input,Latch.framed,Weave.input,List.flatMap_append,Code.append]
  have d : (F).run (F).start (Weave.input (panel a c []))=head 0 := by
    have h := (F).skipped (some 0) (Weave.input (panel a c []))
    rw [Weave.length] at h
    exact h
  unfold Weave.input at d
  rw [d]
  exact marked a c v true

theorem free {u v : List α}
    (h : Weave.input (Latch.input a c u) <+: Weave.input (Latch.input a c v)) :
    Weave.input (Latch.input a c u)=Weave.input (Latch.input a c v) :=
  (F).unique (accepted a c u) (accepted a c v) h

end End

end Rule30.DoubleRelay.Bobbin.Track.Solo
