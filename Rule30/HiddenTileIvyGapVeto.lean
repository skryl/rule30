import Rule30.HiddenTileIvyGapReport

/-! Dropping one actual occupied write or generated contact
discards precisely that appendant. The source words containing
a one are singletons at the moment that one is read. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Literal (Mounted slots)
open Fifo (line)
open Twig (state reset Strike)
open Willow (Slot older newer)

variable {x : Row} {n k d j : Nat} {c b : Bool}

theorem slot.occupied (a : older (slot n c b k)=true) :
    (phase n k=0 ∧ slot n c b k=3) ∨ (phase n k=last n ∧ slot n c b k=2) := by
  generalize e : slot n c b k=i at *
  have l := slot.live n c b k
  rw [e] at l
  rcases l with rfl|⟨z,rfl|rfl⟩|⟨_,_,rfl⟩|⟨z,rfl⟩
  · contradiction
  · contradiction
  · exact Or.inl ⟨z,rfl⟩
  · contradiction
  exact Or.inr ⟨z,rfl⟩

theorem resetEmpty (a : older (slot n c b k)=true) :
    reset (control n c) 0 (header b) k=0 := by
  rw [reset,Nat.zero_add]
  change control n c k (Willow.pair false (newer (slot n c b k)))=0
  rcases slot.occupied a with ⟨l,e⟩|⟨l,e⟩
  · rw [e,control,if_pos l,if_neg (by decide)]
  rw [e];exact zero _ _ _

theorem gone (a : older (slot n c b k)=true) (u : Nat) :
    updated (control n c) 0 (header b) k (k+1+u)=0 := by
  rw [updated.after,resetEmpty a]
  induction u with
  | zero => rfl
  | succ u ih => rw [state,ih,zero]

theorem edited (a : older (slot n c b k)=true) (u : Nat) :
    older (updated (control n c) 0 (header b) k u)=
      if u<k then older (slot n c b u) else false := by
  rcases Nat.lt_trichotomy u k with l|rfl|l
  · rw [updated,if_pos l,if_pos l]
    rfl
  · rw [updated,if_neg (by omega),if_pos rfl,if_neg (by omega),Willow.pair.left]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤u by omega)
  rw [gone a,if_neg (by omega)]
  rfl

theorem Loaded.discard (g : Loaded x n c b) (a : occupied x k) (v : Strike d j) :
    line (program n c) [b] k=[true] ∧
      ∀u,tape n (k+1+u) (slots (veto x k d j) (k+1+u))=[] := by
  have z : older (slot n c b k)=true := (Mounted.read g k).mp a
  constructor
  · rw [←(source n c b k).2]
    change tape n k (slot n c b k)=[true]
    rcases slot.occupied z with e|e <;> rw [e.2] <;> rfl
  intro u
  rw [Mounted.editedPacket g a v,gone z,empty]

theorem Loaded.filtered (g : Loaded x n c b) (a : occupied x k) (v : Strike d j) (t : Nat) :
    riseAt (veto x k d j) 0 t ↔
      ∃q,t=anchor q+18 ∧ q+1<k ∧ marked n c b (q+1) := by
  have z : older (slot n c b k)=true := (Mounted.read g k).mp a
  rw [Mounted.revisedRise g a v]
  apply exists_congr
  intro q
  rw [edited z,edited z,rising]
  by_cases u : q+1<k
  · rw [if_pos (by omega),if_pos u,and_iff_right u]
  rw [if_neg u]
  simp [u]

end Rule30.HiddenTile.Ivy.Gap
