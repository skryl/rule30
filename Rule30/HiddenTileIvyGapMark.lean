import Rule30.HiddenTileIvyGapStep

/-! The marked phase is exactly a rising edge. This uses
the previous raw sample and the next actual occupied job. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Fifo (line config)
open Twig (state)
open Willow (Slot older)

def slot (n : Nat) (c b : Bool) (k : Nat) := state (control n c) 0 (header b) k
def marked (n : Nat) (c b : Bool) (k : Nat) :=
  (target n c).marked (config (program n c) [b] k)

variable {n k : Nat} {c b : Bool} {i : Slot}

theorem slot.live (n : Nat) (c b : Bool) (k : Nat) : good n k (slot n c b k) :=
  (source n c b k).1

theorem slot.next (n : Nat) (c b : Bool) (k : Nat) :
    slot n c b (k+1)=control n c k (slot n c b k) := by
  rw [slot,state,Nat.zero_add];rfl

theorem slot.head (n : Nat) (c b : Bool) (k : Nat) :
    (line (program n c) [b] k).head?=some true ↔ older (slot n c b k)=true := by
  have a := (slot.live n c b k).head
  rw [slot,(source n c b k).2] at a
  rw [slot,←a]
  cases (line (program n c) [b] k).head? <;> simp

theorem marked.active (n : Nat) (c b : Bool) (k : Nat) :
    marked n c b k ↔ k%2=1 ∧ older (slot n c b k)=true := by
  change ((config (program n c) [b] k).phase=(target n c).mark ∧
      (line (program n c) [b] k).head?=some true) ↔ _
  rw [←slot.head]
  by_cases a : (line (program n c) [b] k).head?=some true
  · have d : line (program n c) [b] k≠[] := by intro e;rw [e] at a;contradiction
    rw [Fifo.phase d,Fin.ext_iff]
    rfl
  simp [a]

theorem marked.exact (n : Nat) (c b : Bool) (k : Nat) :
    marked n c b k ↔ slot n c b k=2 := by
  rw [marked.active,←parity n k]
  generalize e : slot n c b k=i
  have a := slot.live n c b k
  rw [e] at a
  rcases a with rfl|⟨z,rfl|rfl⟩|⟨_,_,rfl⟩|⟨z,rfl⟩
  · simp [show older 0=false by rfl,show (0:Slot)≠2 by decide]
  · rw [z];decide
  · rw [z];decide
  · simp [show older 1=false by rfl,show (1:Slot)≠2 by decide]
  rw [z,show last n%2=1 by unfold last zeros;omega]
  decide

theorem rising (n : Nat) (c b : Bool) (k : Nat) :
    marked n c b (k+1) ↔
      older (slot n c b k)=false ∧ older (slot n c b (k+1))=true := by
  rw [marked.exact,slot.next]
  generalize e : slot n c b k=i
  have a := slot.live n c b k
  rw [e] at a
  rcases a with rfl|⟨z,rfl|rfl⟩|⟨l,u,rfl⟩|⟨z,rfl⟩
  · rw [zero];decide
  · rw [control,if_pos z];decide
  · rw [control,if_pos z];decide
  · rw [control,if_neg (by omega),if_neg (by omega),if_pos rfl]
    split <;> decide
  rw [control,if_neg (by unfold last at z;omega),if_pos z]
  cases c <;> decide

end Rule30.HiddenTile.Ivy.Gap
