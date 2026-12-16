import Rule30.DoubleRelayBobbinTrackLatchDuoEastBeam

/-! Allocate any finite number of retry windows to each literal
command. Counts may increase or decrease arbitrarily. Whole windows
are ordered independently of which Flare phases will be chosen. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Flex
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (P v : Word) (N : Nat → Nat) (wants : ∀i,Fin (N i) → Int)

def capacity : Nat → Nat
  | 0 => N 0
  | i+1 => capacity i+N (i+1)

theorem bound (i : Nat) : N i≤capacity N i := by
  cases i <;> rw [capacity] <;> omega

theorem grows {i l : Nat} (a : i<l) : capacity N i≤capacity N l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le (by omega : i≤l) with e|rfl
    · rw [capacity]
      have := ih e
      omega
    rw [capacity]
    omega

def beginAt (i : Nat) (j : Fin (N i)) := 143*capacity N i+143*j.val

def candidate (i : Nat) (j : Fin (N i)) (s : Slot) := beginAt N i j+s.val

def retry (i : Nat) (j : Fin (N i)) :=
  candidate N i j (aligned P v i (beginAt N i j) (wants i j))

def which (i k : Nat) : Prop := ∃j,retry P v N wants i j=k

theorem window (i : Nat) (j : Fin (N i)) (s : Slot) :
    0<candidate N i j s ∧ 143*capacity N i≤candidate N i j s ∧
      candidate N i j s<286*capacity N i := by
  have := bound N i
  unfold candidate beginAt
  omega

theorem positive (i : Nat) (j : Fin (N i)) : 0<retry P v N wants i j :=
  (window N i j _).1

theorem ordered (i : Nat) {j k : Fin (N i)} (u : j<k) :
    retry P v N wants i j<retry P v N wants i k := by
  unfold retry candidate beginAt
  omega

theorem scale {i l : Nat} (a : i<l) (j : Fin (N i)) (k : Fin (N l)) :
    retry P v N wants i j≤2*retry P v N wants l k := by
  have b := grows N a
  unfold retry candidate beginAt
  have := bound N i
  omega

theorem phases {P : Word} (t : Tuned P) (v : Word) (N : Nat → Nat) (i : Nat)
    (j : Fin (N i)) (x : Int) :
    ∃s : Slot,∀r : Slot,flare P v i (candidate N i j r)=x%143 ↔ r=s :=
  unique v t i (beginAt N i j) x

theorem phase {P : Word} (t : Tuned P) (v : Word) (N : Nat → Nat)
    (wants : ∀i,Fin (N i) → Int) (i : Nat) (j : Fin (N i)) :
    flare P v i (retry P v N wants i j)=(wants i j)%143 :=
  (allPhases v t _ _ _ _).mpr rfl

theorem selected (ne : ∀i,0<N i) (i : Nat) : ∃k,which P v N wants i k :=
  ⟨_,⟨⟨0,ne i⟩,rfl⟩⟩

theorem safe {i k : Nat} (h : which P v N wants i k) : 0<k := by
  obtain ⟨j,rfl⟩ := h
  exact positive P v N wants i j

theorem ahead {i l r s : Nat} (a : i<l) (u : which P v N wants i r)
    (y : which P v N wants l s) : r≤2*s := by
  obtain ⟨j,rfl⟩ := u
  obtain ⟨k,rfl⟩ := y
  exact scale P v N wants a j k

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Flex
