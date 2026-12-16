import Rule30.TrackLyricAlarm

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

/-- One surviving data pulse somewhere in each tail of each residue
    class modulo forty. The three unconditional background pulses stay. -/
def Fair (η : Lane) := ∀t,∃i d,η (t+40*i)=some d

def sparse (f : Nat → Nat) (k : Nat) : Option Nat :=
  if (List.range (k+1)).any (fun i => i+40*f i==k) then some 0 else none

theorem selected (f : Nat → Nat) (k d : Nat) :
    sparse f k=some d ↔ d=0 ∧ ∃i,k=i+40*f i := by
  rw [sparse]
  simp only [List.any_eq_true,List.mem_range,beq_iff_eq]
  split
  · rename_i h
    obtain ⟨i,_,e⟩ := h
    simp [show ∃i,k=i+40*f i from ⟨i,e.symm⟩,eq_comm]
  rename_i h
  constructor
  · intro a;contradiction
  rintro ⟨_,i,e⟩
  exact False.elim (h ⟨i,by omega,e.symm⟩)

theorem fair (f : Nat → Nat) : Fair (sparse f) :=
  fun t => ⟨f t,0,(selected _ _ _).mpr ⟨rfl,t,rfl⟩⟩

theorem onTime (P : CTS.Program) (u : Word) (f : Nat → Nat) : Drop P u (sparse f) := by
  intro k d a
  rw [((selected f k d).mp a).1]
  exact ⟨Nat.zero_le _,Nat.dvd_zero _⟩

theorem noInput {P : CTS.Program} {u : Word} {x : Row}
    (q : Ongoing P u) (r : TrackAria.Loaded x u) (t : Nat) :
    ¬showAfter P x (fun _ => Option.none) t := by
  intro a
  obtain ⟨_,_,g,_⟩ := sound q r (η:=fun _ => Option.none) (by intro k d h;contradiction) _ a
  contradiction

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

variable {e : Encoding} {Q v : Word} {η : Lane} {H : Prop} (g : Latch.Emitter Q v H)
    (r : TrackAria.Fixed e) (w : Drop (Latch.table Q) (Weave.input v) η)

include g r w in
theorem necessary (t : Nat) :
    showAfter (Latch.table Q) (e.row (Weave.input v)) η t → H := by
  intro a
  apply Classical.byContradiction
  intro n
  obtain ⟨k,d,_,b⟩ := sound g.ongoing (r _) w t a
  exact Nat.not_lt.mpr b (TrackAria.silence g n k)

include g r w in
theorem detects (h : Fair η) (t : Nat) :
    showAfter (Latch.table Q) (e.row (Weave.input v)) η t ↔ H := by
  refine ⟨necessary g r w t,?_⟩
  intro a
  obtain ⟨k,y⟩ := TrackAria.repeating g a
  obtain ⟨i,d,b⟩ := h (k+40*t)
  rw [show k+40*t+40*i=k+40*(t+i) by omega] at b
  exact positiveAfter g.ongoing (r _) w t (k:=k+40*(t+i)) (by omega) b
    (Nat.le_trans (Nat.le_of_eq (y (t+i))) (by decide : 8≤10))

end Rule30.TrackLyric
