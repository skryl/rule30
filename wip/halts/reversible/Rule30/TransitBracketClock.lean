import Rule30.TransitBracketWeights

/-!
For the ordinary pilot, any fixed clock modulus admits a forbidden
range of rational velocities, even with an arbitrary startup delay.
Each alarm may look for any fixed finite movie or any predicate on
the whole right half-line over finitely many rows.
-/
namespace Rule30.Transit.Bracket.Pilot
open Rotor.Front.Pair.Compass
open Pulse (Word)
open _root_.Rule30.Plan (pilot)
open Queue.Filter (Mark)

def forbidden (f : Bracket.Plan Word) (m L : Nat) :=
  ∀ p q w, 0<p → L*q≤w*p → ∀ r s o z, ∀ A : MovieTest z,
    ¬(∀ x, Mark pilot x ↔ observe (allowed p q r s w) m o A (f.row x))

variable {f : Bracket.Plan Word} {B C m : Nat}

theorem blocks (h : Tail f) (e : Switch f B C) (v : 1<B) (c : 0<C) (pos : 0<m) :
    ∃ L : Nat, 0<L ∧ forbidden f m L := by
  obtain ⟨a,b,u,r,g,k,l⟩ := anyClock h e v c pos
  exact ⟨a+b,by omega,fun _ _ _ ht w phase start o _ A =>
    l.noMovie g k ht w phase start o A⟩

theorem binaryClock (pos : 0<m) : ∃ L : Nat, 0<L ∧ forbidden (Binary.setup program) m L :=
  blocks binaryTail binary (by decide) (Nat.mul_pos (by decide) active) pos

theorem hexClock (pos : 0<m) : ∃ L : Nat, 0<L ∧ forbidden Hex.board m L :=
  blocks hexTail hex (by decide) (by decide) pos

theorem bellClock (pos : 0<m) (z : Nat) :
    ∃ L : Nat, 0<L ∧ forbidden (Chime.setup pilot z) m L :=
  blocks (bellTail z) (bell z) (by decide) (by decide) pos

end Rule30.Transit.Bracket.Pilot