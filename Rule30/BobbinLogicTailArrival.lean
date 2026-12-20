import Rule30.BobbinLogicTailAffineProgram
import Rule30.BobbinLogicReturnRotate

/-! A strict decrease of the remaining exhaustion time is enough
for control flow which can loop forever. Partial sweeps can be
inserted before or after a strict transition. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Empty (a : State) (n : Nat) := (turns a n).ones=[]

/-- If the two source states drain, the target drains at least
`credit` sweeps sooner. An infinite lifetime is preserved both ways. -/
structure Ahead (a b : State) (credit : Nat) : Prop where
  complete : drains b → drains a
  sound : ∀k,Empty a k → credit≤k ∧ Empty b (k-credit)

variable {a b c : State} {k n m i j : Nat}

theorem Empty.more (h : Empty a k) (l : k≤n) : Empty a n := by
  induction l with
  | refl => exact h
  | step _ ih =>
    unfold Empty at *
    rw [turns,turn,ih,send.nil]

theorem Ahead.iff (h : Ahead a b n) : drains a ↔ drains b :=
  ⟨fun ⟨k,e⟩ => ⟨_,(h.sound k e).2⟩,h.complete⟩

theorem Ahead.refl (a : State) : Ahead a a 0 :=
  ⟨id,fun _ h => ⟨Nat.zero_le _,h⟩⟩

theorem Ahead.thenStep (h : Ahead a b m) (g : Ahead b c n) : Ahead a c (m+n) where
  complete p := h.complete (g.complete p)
  sound k e := by
    obtain ⟨s,t⟩ := h.sound k e
    obtain ⟨u,v⟩ := g.sound _ t
    exact ⟨by omega,by rw [←Nat.sub_sub];exact v⟩

theorem Ahead.weaken (h : Ahead a b m) (l : n≤m) : Ahead a b n where
  complete := h.complete
  sound k e := by
    obtain ⟨s,t⟩ := h.sound k e
    exact ⟨by omega,t.more (by omega)⟩

/-- No live input must arrive at the target's literal initial state.
The two runs can coincide after positive delays on both sides.
Liveness through `j` handles a possible early stop in the target. -/
theorem delayed (l : j<i) (alive : ¬Empty a j) (e : turns a i=turns b j) :
    Ahead a b 1 where
  complete h := (Depth.drop a i).mpr (e.symm ▸ (Depth.drop b j).mp h)
  sound k h := by
    have g : j<k := Nat.lt_of_not_ge (fun x => alive (h.more x))
    have u := h.more (show k≤i+(k-1-j) by omega)
    rw [Empty,turns.add,e,←turns.add,show j+(k-1-j)=k-1 by omega] at u
    exact ⟨by omega,u⟩

/-- One prefix consumed on the original queue. -/
inductive Cut : State → State → Prop where
  | portion {p q : Digit} {x y z : Tape} (e : send p x=⟨q,z⟩) :
      Cut ⟨p,x++y⟩ ⟨q,y++z⟩

theorem Cut.real (h : Cut a b) (w : Word) (t : Nat) (e : read w t=a) :
    ∃s,t≤s ∧ read w s=b := by
  cases h with
  | portion f => exact Rotate.portion e f

theorem Cut.other (h : Cut a b) : Cut b (turn a) := by
  cases h with
  | @portion p q x y z e =>
    cases f : send q y with
    | mk r w =>
      change Cut _ (send p (x++y))
      rw [send.append,e]
      change Cut _ (pre z (send q y))
      rw [f]
      exact Cut.portion f

theorem Cut.forward (h : Cut a b) (e : Empty a k) : Empty b k := by
  induction k generalizing a b with
  | zero =>
    cases h with
    | @portion p q x y z f =>
      change x++y=[] at e
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
      rw [send.nil] at f
      obtain ⟨rfl,rfl⟩ := State.mk.inj f
      rfl
  | succ k ih =>
    rw [Empty,Nat.add_comm,turns.add] at e ⊢
    exact ih h.other.other e

theorem Cut.step (h : Cut a b) : Ahead a b 0 where
  complete := by
    rintro ⟨k,e⟩
    exact (Depth.drop a 1).mpr ⟨k,h.other.forward e⟩
  sound k e := ⟨Nat.zero_le _,h.forward e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
