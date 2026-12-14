import Rule30.ForwardWallGrowth

/-!
An uninterrupted eight-tick controller on the same orbit as the
growing bank. Its first one is at ray zero, with an equal pair next.
-/
namespace Rule30.ForwardWall
open RingScan

structure Root (x : Tape) : Prop where
  high : x 0=true
  equal : x 1=x 2

def root (x : Tape) := locate x 1

variable {x : Tape}

theorem Root.one (h : Root x) :
    Root (push x) ∧ push x 2=(!x 2) := by
  have a : push x 2=(!x 2) := by simp [push,h.high]
  refine ⟨⟨h.high,?_⟩,a⟩
  rw [a,push,h.high,h.equal]
  simp

theorem Root.all (h : Root x) (t : Nat) : Root (steps x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.one.1

theorem Root.unbroken (h : Root x) (len : Nat) : Drive x 1 len :=
  fun t _ => ⟨(h.all t).equal,(h.all t).one.2⟩

theorem Root.active (h : Root x) (r n : Nat) : Active x r n (root x) := by
  apply Active.later (n:=0) _ (Nat.zero_le n)
  exact ⟨show 1≤r+1 by omega,located (h.unbroken 80)⟩

theorem Root.continuous (h : Root x) (n t : Nat) :
    let b := root x
    strip (steps x (b.delay+8*n+t)) 1=((b.anchor x).advance n).word.after t := by
  let b := root x
  have e := (h.active 0 0).running.ready
  change (strip (steps x b.delay) 1).h.ready at e
  change strip (steps x (b.delay+8*n+t)) 1=((b.anchor x).advance n).word.after t
  rw [Nat.add_assoc,steps_add]
  have d : Drive (steps x b.delay) 1 (8*n+t) := (h.all _).unbroken _
  rw [d.law (Nat.le_refl (8*n+t)),←Word.encode _ e,Word.add]
  change ((b.anchor x).word.after (8*n)).after t=_
  rw [State.schedule]

theorem Root.synchronized (h : Root x) (r n : Nat) :
    let b := root x
    strip (steps x (visit r n b)) 1=strip (steps x (b.delay+8*n)) 1 := by
  have a := h.active r 0
  have m := a.future n
  rw [Nat.zero_add] at m
  have e := (h.active r n).read
  rw [m] at e
  exact e.trans (h.continuous n 0).symm

def single (i : Nat) := decide (i=0)

theorem single_root : Root single := ⟨rfl,rfl⟩

theorem single_edge : Edge single 0 := by
  refine ⟨rfl,?_⟩
  intro j h
  simp [single,show j≠0 by omega]

theorem single_start : (root single).delay=6 ∧
    (root single).anchor single=⟨false,false,false,true,false,false⟩ := by
  decide +kernel

end Rule30.ForwardWall
