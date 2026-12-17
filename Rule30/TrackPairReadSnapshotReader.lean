import Rule30.TrackPairReadSnapshotCrop

/-! A stateless decision on the finite current row alone, supplied
from right to left between its two extreme live cells. Its length
selects a test without knowing absolute coordinates, elapsed time,
initial width or input. Computing that test is external work. -/
namespace Rule30.TrackPairRead.Snapshot.Width
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (date valid wins plan)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2400000

def reader (p : CTS.Program) (cap : Nat → Nat) (bits : Word) : Bool :=
  let s := virtual p bits
  match select p s with
  | none => false
  | some m => let n := cost .calibrated p m
              decide (n≤cap s) && reads (extract p bits) 0 n

theorem atWidth (p : CTS.Program) (cap : Nat → Nat) (w : Word) (t : Nat) :
    reader p cap (newest p w t)=true ↔
      ∃e,t+lead p w=date p e ∧ valid p e ∧ wins p w e ∧
         cost .calibrated p w.length≤cap (t+lead p w) := by
  simp only [reader,clockless,relative]
  constructor
  · intro h
    split at h
    · contradiction
    rename_i m d
    obtain ⟨e,j,a,b,rfl⟩ := (selected ..).mp d
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have k := (cropped j a b).mp h.2
    have l := ((expected ..).mp k).2
    have o := h.1
    rw [l] at o
    exact ⟨e,j,a,k,o⟩
  rintro ⟨e,j,a,b,y⟩
  obtain ⟨k,f⟩ := (expected ..).mp b
  have r := (selected p (t+lead p w) (initial p e).length).mpr ⟨e,j,a,k,rfl⟩
  simp only [r,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by rwa [f],(cropped j a k).mpr b⟩

theorem complete (p : CTS.Program) (w : Word) {cap : Nat → Nat} (g : grows cap) (cut : Nat) :
    (∃t,cut<t ∧ reader p cap (newest p w t)=true) ↔
       Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←stopWord]
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨e,_,_,b,_⟩ := (atWidth ..).mp h
    exact ⟨plan p e,b⟩
  rintro ⟨h,b⟩
  change h=w++written p h at b
  have z := congrArg List.length b
  rw [List.length_append] at z
  obtain ⟨n,u⟩ := g (cost .calibrated p w.length)
  obtain ⟨e,l,a,y⟩ := TrackFlag.Walk.late p h (cut+n+lead p w) (by omega)
  exact ⟨date p e-lead p w,by omega,(atWidth ..).mpr
    ⟨e,by omega,a,by rw [wins,y];exact b,u _ (by omega)⟩⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ reader Fixed.source cap (newest Fixed.source w t)=true) ↔
      Two.CM.Terminates p s :=
  (complete _ _ g cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    let w := Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ reader Twin.Fixed.program cap (newest Twin.Fixed.program w t)=true) ↔
      Two.CM.Terminates p s :=
  (complete _ _ g cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Snapshot.Width
