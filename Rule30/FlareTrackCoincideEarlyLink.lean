import Rule30.FlareTrackCoincideEarlyPort
import Rule30.FlareTrackCoincideEarlyHold

/-! All four input combinations satisfy the actual rearming port. One branch supplies a generated high at index four while the clock stays intact forever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false


namespace Early
open Nineteen (P input start date)
open Coincide.Early (install)

theorem measured (a b : Bool) (i : Nat) (e : (a || b)=true ∨ i=0) :
    raw P (input a b) i=Coincide.Early.pinCode a b i := by
  simp only [raw,Nineteen.request]
  exact Nineteen.readout a b i e

theorem grounded (m : Nat) (a b : Bool) : relay (install m a b) m P (input a b) := by
  obtain ⟨g,s⟩ := Coincide.Early.startup m a b
  refine ⟨g,s,?_⟩
  intro i o
  by_cases h : (a || b)=true
  · exact (Coincide.Early.live m a b h i).2.trans (measured a b i (.inl h)).symm
  have e : a=false ∧ b=false := by simpa using h
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨d,v⟩ := Coincide.Early.limit o
  rw [measured _ _ i (.inr d)]
  exact v

theorem genuine (m : Nat) (a b : Bool) (h : a || b) (i : Nat) :
    (left (run (install m a b) (11*(4+i))) m=true ↔ High (start a b) (date i+10)) ∧
    (middle (run (install m a b) (11*(4+i))) m=true ↔ High (start a b) (date i)) ∧
    (Coincide.Early.third (run (install m a b) (11*(4+i))) m=true ↔ High (start a b) (date i+20)) := by
  have q := contacts (grounded m a b) (Coincide.Early.available _ _ _ h (4+i))
  rw [Nineteen.request] at q
  exact q

theorem exact (m : Nat) (a b : Bool) :
    Column.detects (install m a b) ↔ Halts CTS.next CTS.halted (start a b) := by
  rw [reports (grounded m a b)]
  constructor
  · rintro ⟨i,h⟩
    exact Triple.sound (P:=P) (s:=(false,input a b)) (by decide) _ h
  intro e
  obtain ⟨rfl,rfl⟩ := (Nineteen.halts a b).mp e
  exact ⟨0,Nineteen.triple⟩

theorem intact (m : Nat) (a b : Bool) :
    Column.Heartbeat.intact (install m a b) ↔ (a || b)=true := by
  have h := (grounded m a b).1.west
  rw [Column.Heartbeat.exact_clock h,←Column.equivalence h,exact,Nineteen.halts]
  cases a <;> cases b <;> decide

theorem isolated (m : Nat) (a b : Bool) (h : a || b) (i : Nat) :
    run (install m a b) (45+11*i) (siteAt m+6)=true ↔ a=false ∧ i=4 := by
  have e := (Coincide.Early.live m a b h i).2
  rw [Coincide.Early.code,Coincide.Early.pinCode,if_pos h] at e
  rw [show 45+11*i=11*(4+i)+1 by omega,run_add]
  change middle (run (install m a b) (11*(4+i))) m=true ↔ _
  generalize left (run (install m a b) (11*(4+i))) m=x at e
  generalize middle (run (install m a b) (11*(4+i))) m=y at e ⊢
  generalize Coincide.Early.third (run (install m a b) (11*(4+i))) m=z at e
  cases x <;> cases y <;> cases z <;> cases a <;> by_cases t : i=4 <;> simp [t] at e ⊢

end Early

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
