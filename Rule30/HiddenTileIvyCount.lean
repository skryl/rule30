import Rule30.HiddenTileIvyHeight

/-! The full queue and the one missing a pair advance by
the very same register map. The command stream does not
consult the input or any later queue length. -/
namespace Rule30.HiddenTile.Ivy.Count
open CTS (Program)
open Willow (Slot older)
open Twig (state input)
open Fifo (Word table takeOne line)

variable {p : Program} {h : Nat → Nat} {k n : Nat} {i : Slot}

theorem Profile.high (s : Profile p h) (k : Nat) :
    tape (h (k+1)) 3=takeOne (table p k) (tape (h k) 3) := by
  rw [tape.full,tape.full]
  rcases s.balance k with ⟨e,u⟩|⟨e,u⟩
  · rw [e,grow (by omega),u]
  rw [e,u,pop]

theorem Profile.step (s : Profile p h) (a : allowed (h k) i) :
    allowed (h (k+1)) (maps p k i) ∧
    tape (h (k+1)) (maps p k i)=takeOne (table p k) (tape (h k) i) := by
  rcases a with rfl|rfl|⟨rfl,l⟩
  · exact ⟨Or.inl rfl,rfl⟩
  · exact ⟨Or.inr (Or.inl rfl),s.high k⟩
  rw [maps.live,tape.live]
  simp only [s.boundary]
  have e : takeOne (table p k) (ones (h k))=ones (h (k+1)) := by
    rcases s.balance k with ⟨b,u⟩|⟨b,u⟩
    · rw [b,grow l,u]
    rw [b,u,pop]
  rw [e]
  split
  · rename_i b
    rw [b]
    exact ⟨Or.inl rfl,rfl⟩
  exact ⟨Or.inr (Or.inr ⟨rfl,by omega⟩),rfl⟩

theorem Profile.missing (s : Profile p h) (k : Nat) :
    allowed (h (k+1)) (maps p k 1) ∧
      tape (h (k+1)) (maps p k 1)=(tape (h k) 3).tail := by
  rw [maps.drop,tape.full]
  rcases s.balance k with ⟨b,e⟩|⟨b,e⟩
  · rw [b,if_neg (by decide),e]
    exact ⟨Or.inr (Or.inr ⟨rfl,by omega⟩),rfl⟩
  rw [b,if_pos rfl,e]
  exact ⟨Or.inr (Or.inl rfl),rfl⟩

theorem Profile.advance (s : Profile p h) (a : allowed (h n) i) (u : Nat) :
    allowed (h (n+u)) (state (maps p) n i u) ∧
      tape (h (n+u)) (state (maps p) n i u)=
        Fifo.rest p n (tape (h n) i) u := by
  induction u with
  | zero => exact ⟨a,rfl⟩
  | succ u ih =>
    rw [←Nat.add_assoc,state,Fifo.rest,←ih.2]
    exact s.step ih.1

theorem Profile.source (s : Profile p h) (a : allowed 1 i) (k : Nat) :
    allowed (h k) (state (maps p) 0 i k) ∧
      tape (h k) (state (maps p) 0 i k)=line p (tape 1 i) k := by
  induction k with
  | zero => rw [s.first];exact ⟨a,rfl⟩
  | succ k ih =>
    rw [state,Nat.zero_add,Fifo.tick,←ih.2]
    exact s.step ih.1

theorem Profile.holds (s : Profile p h) (k : Nat) :
    line p [true,true,true] k=ones (h k+2) := by
  induction k with
  | zero => rw [s.first];rfl
  | succ k ih => rw [Fifo.tick,ih];exact (s.high k).symm

end Rule30.HiddenTile.Ivy.Count
