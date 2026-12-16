import Rule30.TrackFlagCruiseSpace

/-! The maximum of the three ramps is computed in just the current
calendar slot. A positive lag always belongs to an actual event. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Raw (gap slotAt)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

def entry (p : CTS.Program) (e t : Nat) (z : Word) :=
  if e=base (panel p) z then pulse p (P p*beginAt p z) 0 t else 0

def scans (p : CTS.Program) (e t : Nat) (z : Word) :=
  let i := e-base (panel p) z
  if base (panel p) z≤e ∧ i<capacity (panel p) z ∧ ready p z then
    max (pulse p (P p*day p z i false) (i+1) t)
      (pulse p (P p*day p z i true) (i+1) t)
  else 0

variable {p : CTS.Program} {e s d t : Nat}

theorem below (h : Event p e s d) (t : Nat) : pulse p s d t≤lag p t := by
  by_cases a : 0<pulse p s d t
  · have f := (covered h a).1
    change pulse p _ _ t≤max (entry p (slotAt p t) t (label (panel p) (slotAt p t)))
      (scans p (slotAt p t) t (label (panel p) (slotAt p t)))
    rw [f]
    cases h with
    | reset z =>
      have g : Serial.label (panel p) (base (panel p) z)=z := valid (Serial.room (panel p) z).1
      rw [g,entry,if_pos rfl]
      exact Nat.le_max_left _ _
    | photo z i b l =>
      rw [valid l.1]
      apply Nat.le_trans _ (Nat.le_max_right ..)
      simp only [scans,slot,Nat.add_sub_cancel_left]
      rw [if_pos ⟨Nat.le_add_right _ _,l.1,l.2⟩]
      cases b
      · exact Nat.le_max_left _ _
      exact Nat.le_max_right _ _
  omega

theorem witness (h : 0<lag p t) :
    ∃s d, Event p (slotAt p t) s d ∧ lag p t=pulse p s d t := by
  let e := slotAt p t
  let z := label (panel p) e
  let i := e-base (panel p) z
  have l : lag p t=max (entry p e t z) (scans p e t z) := rfl
  rcases Nat.le_total (scans p e t z) (entry p e t z) with y|y
  · rw [Nat.max_eq_left y] at l
    unfold entry at l
    split at l
    · rename_i a
      have f : base (panel p) z = slotAt p t := a.symm
      exact ⟨_,_,f ▸ Event.reset z,l⟩
    omega
  rw [Nat.max_eq_right y] at l
  change lag p t=(if base (panel p) z≤e ∧ i<capacity (panel p) z ∧ ready p z then
    max (pulse p (P p*day p z i false) (i+1) t)
      (pulse p (P p*day p z i true) (i+1) t) else 0) at l
  split at l
  · rename_i a
    have f : slot (panel p) z i=slotAt p t := Nat.add_sub_of_le a.1
    have u (b : Bool) : Event p (slotAt p t) (P p*day p z i b) (i+1) :=
      f ▸ Event.photo z i b a.2
    rcases Nat.le_total (pulse p (P p*day p z i true) (i+1) t)
        (pulse p (P p*day p z i false) (i+1) t) with k|k
    · exact ⟨_,_,u false,l.trans (Nat.max_eq_left k)⟩
    exact ⟨_,_,u true,l.trans (Nat.max_eq_right k)⟩
  omega

theorem short (p : CTS.Program) (t : Nat) : lag p t≤gap p+slotAt p t+2 := by
  by_cases a : 0<lag p t
  · obtain ⟨s,d,v,f⟩ := witness a
    have l := v.distance
    rw [f]
    simp only [pulse]
    repeat' split
    all_goals omega
  omega

theorem range (p : CTS.Program) (t : Nat) :
    -4-↑((t+gap p).log2/2:Nat)≤path p t-↑t ∧
    path p t-↑t≤Queue.stop p+1 := by
  have h := short p t
  have k := blockBound p (t+gap p)
  unfold slotAt Raw.gap at h
  unfold Raw.gap at k
  unfold path Queue.stop Raw.gap
  omega

end Rule30.TrackFlag.Glide.Cruise
