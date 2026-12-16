import Rule30.TrackChimeCourierDrift

/-! A single fixed rolling detector, with no launch date or distance
argument. The gap between sample groups is intentionally very large.
The four guard samples exclude an early start far from the receiver. -/
namespace Rule30.TrackChime.Courier.Sink
open TagRelay.Apex
open HiddenTile.Fir (view)
open Beacon (found)
set_option Elab.async false
set_option maxHeartbeats 1600000

def guard (x : Row) (t : Nat) :=
  run x t sensor=false ∧ run x (t+73400320) sensor=true ∧
  run x (t+73400320+1) sensor=false ∧ run x (t+146800640) sensor=false

def alarm (x : Row) (t : Nat) :=
  guard x t ∧ found false false x (t+5387607416571457)

def row (k : Nat) (b : Bool) (east : Row) :=
  view (initial (prepare 391 k west) b east) (-160-↑k)

variable {x : Row} {k t : Nat} {b : Bool}

theorem ready (k : Nat) (b : Bool) (east : Row) : Launch (row k b east) k b := by
  have h : source (row k b east) 0 k=initial (prepare 391 k west) b east := by
    funext j
    rw [source,run,row,view,view]
    congr 1;omega
  rw [Launch,h]
  exact startup ..

theorem raw (k : Nat) (east : Row) (j : Int) :
    row k false east j≠row k true east j ↔ j=164+↑k := by
  rw [row,row,view,view,only]
  omega

theorem clear (g : Launch x k b) (n : Nat) : guard x (arrival k+116+68144*n) := by
  let t := arrival k+116+68144*n
  change guard x t
  rw [guard,show t+73400320+1=arrival k+17036*(4*n+4308)+9349 by unfold t;omega,
    show t+73400320=arrival k+17036*(4*n+4308)+9348 by unfold t;omega,
    show t+146800640=arrival k+17036*(4*n+8617)+1544 by unfold t;omega,
    show t=arrival k+17036*(4*n)+116 by unfold t;omega,
    atSensor g _ _ (by decide),atSensor g _ _ (by decide),
    atSensor g _ _ (by decide),atSensor g _ _ (by decide)]
  unfold Fixed.tone
  repeat' first | rw [if_neg (by omega)] | decide +kernel

theorem sound (g : Launch x k b) (a : alarm x t) : b=true := by
  have v : broken x t := by
    obtain ⟨p,q,r,s⟩ := a.1
    rw [broken,p,q,r,s]
    decide
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (bounded g v)
  have h := a.2
  rw [e] at h
  exact ((seen g _ _).mp h).1

theorem again (g : Launch x k true) (n : Nat) :
    alarm x (arrival k+116+68144*n) := by
  refine ⟨clear g n,?_⟩
  rw [show arrival k+116+68144*n+5387607416571457=
    arrival k+(36181+68144*(79062095218+n)) by omega,seen g]
  exact ⟨rfl,_,rfl⟩

theorem exact (g : Launch x k b) : (∃t,alarm x t) ↔ b=true := by
  constructor
  · rintro ⟨_,a⟩;exact sound g a
  rintro rfl
  exact ⟨_,again g 0⟩

theorem forever (g : Launch x k b) : (∀u,∃t,u≤t ∧ alarm x t) ↔ b=true := by
  constructor
  · intro a
    obtain ⟨_,_,h⟩ := a 0
    exact sound g h
  rintro rfl u
  exact ⟨_,by omega,again g u⟩

end Rule30.TrackChime.Courier.Sink
