import Rule30.DoubleRelayBobbinTrackRetryReader
import Rule30.DoubleRelayBobbinTrackFixed

/-! A total Boolean query with no input-size advice. A scan budget
equal to the requested command suffices, since a longer tape cannot
yet have emptied. Every later query returns true as well. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

/-- If the early channel is omitted the two retained bits can be
decoded without the reference clock, even at a new address. -/
theorem direct (q : Queue.Panel) (x : Row) (j t r : Nat) :
    read q x j t r .early =
      if value q x j t r .head then
        (if value q x j t r .late then none else some false)
      else some true := rfl

def stopped (s : Plans) (size d : Nat) (x : Row) (n : Nat) :=
  query s size d x n n == some none

variable (s : Plans) (p : CTS.Program) (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)
local notation "C" => CTS.initial p w

theorem exact_answer (n : Nat) :
    stopped s p.size D X n=true ↔ CTS.halted (iterateSource CTS.next C n) := by
  rw [stopped,beq_iff_eq,total]
  split
  · rw [Option.some.injEq,List.head?_eq_none_iff]
    rfl
  rename_i h
  exact iff_of_false (by simp) (fun g => h (consumption C g))

theorem chronological (h : Halts CTS.next CTS.halted C) :
    ∃n,∀k,n≤k → stopped s p.size D X k=true := by
  obtain ⟨n,g⟩ := h
  refine ⟨n,fun k l => (exact_answer ..).mpr ?_⟩
  exact (signal ⟨s.work.lost,fun i => rounds (s.work.lag i)⟩ p w k 0).mp
    (persists _ p w n g k l 0)

theorem arbitrary_omissions (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n)
    (cut : Nat) :
    (∃n,cut≤n ∧ service n ∧ stopped s p.size D X n=true) ↔ Halts CTS.next CTS.halted C := by
  constructor
  · rintro ⟨n,_,_,e⟩
    exact ⟨n,(exact_answer ..).mp e⟩
  intro g
  obtain ⟨m,h⟩ := chronological s p w g
  obtain ⟨n,l,e⟩ := live (max cut m)
  exact ⟨n,by omega,e,h n (by omega)⟩

theorem first {n : Nat} (h : stopped s p.size D X n=true)
    (quiet : ∀i,i<n → stopped s p.size D X i=false) (k : Nat) :
    stopped s p.size D X k=true ↔ n≤k := by
  constructor
  · intro a
    exact Nat.le_of_not_gt (fun l => Bool.noConfusion ((quiet k l).symm.trans a))
  intro g
  rw [exact_answer] at h ⊢
  have z := remaining C h k
  rw [Nat.sub_eq_zero_of_le g] at z
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Encoding.row Fixed.encoding (Fixed.input prog z)

theorem universal (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤n ∧ service n ∧ stopped s 8 (Queue.data Fixed.source).length U n=true) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (arbitrary_omissions s Fixed.source (Fixed.input prog z) service live cut).trans
    (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Reader
