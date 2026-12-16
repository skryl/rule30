import Rule30.ForwardLoomBobbinPop

/-! The reduced FIFO can run one high digit per visit instead of
one entire generation. This lemma is independent of any bound on
the initial queue or on its subsequent growth. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Fifo (State Tape Digit pre send pop turn turns drains)

def pops (s : State) : Nat → State
  | 0 => s
  | n+1 => pop (pops s n)

theorem pops_add (s : State) (m n : Nat) : pops s (m+n)=pops (pops s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,pops,ih,pops]

theorem pop_first (s : State) (n : Nat) : pops s (n+1)=pops (pop s) n := by
  rw [Nat.add_comm,pops_add]
  rfl

theorem sweep (q : Digit) (x y : Tape) :
    pops ⟨q,x++y⟩ x.length=pre y (send q x) := by
  induction x generalizing q y with
  | nil => simp [pops,Fifo.send.nil,pre]
  | cons r x ih =>
    rw [List.length_cons,pop_first,List.cons_append,pop]
    dsimp only
    rw [List.append_assoc,ih,Fifo.send.cons,Fifo.pre.assoc]

theorem generation (s : State) : pops s s.ones.length=turn s := by
  have h := sweep s.write s.ones []
  rwa [List.append_nil,Fifo.pre.nil] at h

theorem persists {s : State} (z : s.ones=[]) (n : Nat) : pops s n=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pops,ih,pop,z]

theorem complete (s : State) (n : Nat) : ∃j,pops s j=turns s n := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨j,h⟩ := ih
    exact ⟨j+(turns s n).ones.length,by rw [pops_add,h,generation,turns]⟩

theorem forward (n : Nat) (s : State) (h : (pops s n).ones=[]) : drains s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases z : s.ones=[]
    · exact ⟨0,z⟩
    have p := List.length_pos_iff.mpr z
    have d : drains (turn s) := by
      by_cases a : n≤s.ones.length
      · have u := persists h (s.ones.length-n)
        rw [←pops_add,Nat.add_sub_of_le a,generation] at u
        exact ⟨0,by rw [turns,u];exact h⟩
      apply ih (n-s.ones.length) (by omega)
      rwa [←generation,←pops_add,Nat.add_sub_of_le (by omega)]
    obtain ⟨k,l⟩ := d
    exact ⟨1+k,by rw [Fifo.turns.add];exact l⟩

theorem equivalent (s : State) : (∃n,(pops s n).ones=[]) ↔ drains s := by
  constructor
  · rintro ⟨n,h⟩
    exact forward n s h
  rintro ⟨n,h⟩
  obtain ⟨j,l⟩ := complete s n
  exact ⟨j,by rwa [l]⟩

theorem exhaust (w : HiddenTile.Ivy.Fifo.Word) :
    (∃n,(pops (Fifo.scan 0 w) n).ones=[]) ↔
      ∃t,HiddenTile.Ivy.Fifo.line source w t=[] :=
  (equivalent _).trans (Fifo.halt w).symm

end Rule30.TagRelay.Apex.Pin.Shuttle
