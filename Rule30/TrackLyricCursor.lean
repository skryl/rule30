import Rule30.TrackLyricStep

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt camera)

def cursor (L : Lane) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => after L (cursor L n)

def train (L : Lane) (n : Nat) := atPoint L (cursor L n)

theorem count (x : Option Nat) : 3≤length x := by cases x <;> simp [length]

theorem legal (L : Lane) (n : Nat) :
    (cursor L n).1≤n ∧ (cursor L n).2<length (L (cursor L n).1) := by
  induction n with
  | zero =>
    simp only [cursor];have := count (L 0);omega
  | succ n ih =>
    rw [cursor,after]
    split <;> dsimp only <;> have := count (L ((cursor L n).1+1)) <;> omega

theorem atRank (L : Lane) (i r : Nat) (s : cursor L i=(r,0))
    {j : Nat} (b : j<length (L r)) : cursor L (i+j)=(r,j) := by
  induction j with
  | zero => exact s
  | succ j ih =>
    rw [←Nat.add_assoc,cursor,ih (by omega)]
    simp [after,b]

theorem visit (L : Lane) (r : Nat) : ∃i,cursor L i=(r,0) := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨i,s⟩ := ih
    have b := count (L r)
    refine ⟨i+(length (L r)-1)+1,?_⟩
    rw [cursor,atRank L i r s (by omega)]
    simp [after,show length (L r)-1+1=length (L r) by omega]

theorem actual (L : Lane) (i : Nat) : Event L (cursor L i).1 (train L i) :=
  (covers _ _ _).mpr ⟨_,(legal L i).2,rfl⟩

theorem reaches {L : Lane} {r t : Nat} (a : Event L r t) : ∃i,train L i=t := by
  obtain ⟨j,b,e⟩ := (covers _ _ _).mp a
  obtain ⟨i,h⟩ := visit L r
  exact ⟨i+j,by rw [train,atPoint,atRank L _ _ h b];exact e⟩

variable {L : Lane} (v : Proper L)

include v in
theorem schedule : Schedule (train L) :=
  ⟨fun i => (inside v (actual L i)).2.2,fun i => (transition v _ (legal L i).2).1⟩

include v in
theorem verdict (i : Nat) :
    good (Strike.prior (train L) (i+1)) ↔
      Early L (cursor L i).1 ∧ (cursor L i).2<2 :=
  (transition v _ (legal L i).2).2

end Rule30.TrackLyric
