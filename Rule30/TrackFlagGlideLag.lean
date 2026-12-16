import Rule30.TrackFlagGlideCalendar

/-! The maximum of the three ramps is computed in just the current
calendar slot. A positive lag always belongs to an actual event. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

def entry (p : CTS.Program) (e t : Nat) (z : Word) :=
  if e=base (panel p) z then excursion (P p*beginAt p z) 0 t else 0

def scans (p : CTS.Program) (e t : Nat) (z : Word) :=
  let i := e-base (panel p) z
  if base (panel p) z≤e ∧ i<capacity (panel p) z ∧ ready p z then
    max (excursion (P p*day p z i false) (i+1) t)
      (excursion (P p*day p z i true) (i+1) t)
  else 0

def lag (p : CTS.Program) (t : Nat) :=
  let e := block p t
  let z := label (panel p) e
  max (entry p e t z) (scans p e t z)

def path (p : CTS.Program) (t : Nat) : Int :=
  (panel p).source+2+↑t-↑(lag p t)

variable {p : CTS.Program} {e s d t : Nat}

theorem Event.below (h : Event p e s d) (t : Nat) : excursion s d t≤lag p t := by
  by_cases a : 0<excursion s d t
  · have f := (h.cover a).1
    simp only [lag,f]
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
    ∃s d, Event p (block p t) s d ∧ lag p t=excursion s d t := by
  let e := block p t
  let z := label (panel p) e
  let i := e-base (panel p) z
  have l : lag p t=max (entry p e t z) (scans p e t z) := rfl
  rcases Nat.le_total (scans p e t z) (entry p e t z) with y|y
  · rw [Nat.max_eq_left y] at l
    unfold entry at l
    split at l
    · rename_i a
      have f : base (panel p) z = block p t := a.symm
      exact ⟨_,_,f ▸ Event.reset z,l⟩
    omega
  rw [Nat.max_eq_right y] at l
  change lag p t=(if base (panel p) z≤e ∧ i<capacity (panel p) z ∧ ready p z then
    max (excursion (P p*day p z i false) (i+1) t)
      (excursion (P p*day p z i true) (i+1) t) else 0) at l
  split at l
  · rename_i a
    have f : slot (panel p) z i=block p t := Nat.add_sub_of_le a.1
    have u (b : Bool) : Event p (block p t) (P p*day p z i b) (i+1) :=
      f ▸ Event.photo z i b a.2
    rcases Nat.le_total (excursion (P p*day p z i true) (i+1) t)
        (excursion (P p*day p z i false) (i+1) t) with k|k
    · exact ⟨_,_,u false,l.trans (Nat.max_eq_left k)⟩
    exact ⟨_,_,u true,l.trans (Nat.max_eq_right k)⟩
  omega

theorem short (p : CTS.Program) (t : Nat) : lag p t≤block p t+3 := by
  by_cases a : 0<lag p t
  · obtain ⟨s,d,v,f⟩ := witness a
    have l := v.distance
    rw [f,excursion]
    split <;> omega
  omega

theorem blockBound (p : CTS.Program) (t : Nat) : block p t≤t.log2/2 := by
  have d : t/P p/3≤t := Nat.le_trans (Nat.div_le_self ..) (Nat.div_le_self ..)
  by_cases l : t/P p/3=0
  · rw [block,epoch,l,Nat.log2_zero];omega
  have y := Nat.log2_self_le l
  have tt : t≠0 := fun e => l (by rw [e,Nat.zero_div,Nat.zero_div])
  have z := (Nat.le_log2 tt).mpr (Nat.le_trans y d)
  unfold block epoch
  omega

theorem range (p : CTS.Program) (t : Nat) :
    (panel p).source-1-↑(t.log2/2:Nat)≤path p t-↑t ∧
    path p t-↑t≤(panel p).source+2 := by
  have := short p t
  have := blockBound p t
  unfold path
  omega

end Rule30.TrackFlag.Glide
