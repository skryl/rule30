import Rule30.QuickChimeDecode
import Rule30.CompassBellCrestTempoFieldCarryChimeBell

/-! The same passive detector on both tag tables and their marked
instructions. The fixed endpoint is the last sample, not the first. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
open Pulse (Word)

theorem contact {x : Row} {m : Menu} (h : Loaded m 0 x) (t : Nat) :
    report (run x) t ↔ ∃k,t=reply x (k+1)+8127 ∧ mark x (k+1)=true := by
  have p (k : Nat) (e : mark x k=true) : reply x k=period*k+1101 := by
    have a := h.request k
    rw [e] at a
    have r := (Bool.and_eq_true _ _).mp a.symm
    rw [reply,(Loaded.live h k).2,r.1]
    rfl
  simp only [accelerated h.signals,h.report]
  constructor
  · rintro ⟨u,⟨k,rfl,e⟩,ht⟩
    refine ⟨k,?_,e⟩
    rw [p _ e]
    unfold anchor period at *
    omega
  rintro ⟨k,rfl,e⟩
  refine ⟨_,⟨k,rfl,e⟩,?_⟩
  rw [p _ e]
  unfold anchor period
  omega

theorem same {x : Row} {m : Menu} (h : Loaded m 0 x) (t : Nat) :
    report (run x) t ↔ Tag.reports x (t+31291) := accelerated h.signals

theorem old (w : Word) (t : Nat) :
    report (run (Tag.seed w)) t ↔
      ∃k,Tag.target.marked (Tag.go (Tag.start w) (Tag.date w k+1)) ∧
        t=reply (Tag.seed w) k+8127 := by

  rw [same (x:=Tag.seed w) (activated (Tag.menu w) false).1,Tag.occurrence]
  apply exists_congr
  intro k
  constructor <;> rintro ⟨m,e⟩ <;> exact ⟨m,by omega⟩

theorem generated (w : Word) (t : Nat) :
    report (run (Chime.seed w)) t ↔
      ∃k,Chime.target.marked (Chime.go (Chime.start w) (Chime.date w k+1)) ∧
        t=reply (Chime.seed w) k+8127 := by
  rw [same (x:=Chime.seed w) (activated (Chime.menu w) false).1,Chime.occurrence]
  apply exists_congr
  intro k
  constructor <;> rintro ⟨m,e⟩ <;> exact ⟨m,by omega⟩

theorem iffSource (w : Word) :
    (∃t,report (run (Chime.seed w)) t) ↔
      Halts CTS.next Chime.target.marked (Chime.start w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨_,q,_⟩ := (generated w t).mp h
    exact ⟨_,q⟩
  rintro ⟨i,h⟩
  obtain ⟨k,rfl⟩ := Chime.active w i h
  exact ⟨_,(generated w _).mpr ⟨k,h,rfl⟩⟩

theorem twins (s : Bool) (t : Nat) :
    report (run (Chime.row s)) t ↔ s=false ∧ ∃n,t=158449+447663*n := by
  rw [same (x:=Chime.row s) (activated (Chime.menu [false]) s).1,Chime.reportsTwin]
  apply and_congr_right
  intro _
  apply exists_congr
  intro _
  omega


theorem observed (w : Word) (k t : Nat) (e f : Bool) :
    report (trace (Chime.seed w) k e f) t ↔ Chime.observed w k e f (t+31291) :=
  accelerated (edited _ _ _ _)

theorem veto (e f : Bool) (t : Nat) :
    report (trace (Chime.seed [false]) 1 e f) t ↔ e=f ∧ ∃n,t=158449+447663*n := by
  rw [observed,Chime.twinEdits]
  apply and_congr_right
  intro _
  apply exists_congr
  intro _
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
