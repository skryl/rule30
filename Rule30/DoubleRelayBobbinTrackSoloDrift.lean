import Rule30.DoubleRelayBobbinTrackSoloDriftLink

/-! One stationary listener accepts all displacements encoded by unknown finite words. Sufficient physical distance makes any chosen finite prefix post-emission, without changing the infinite verdict. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

namespace Fixed

open Solo.Fixed (decoder accepts)
open Latch.Script (program)
variable {m : Nat} (q : Bobbin.Script.Table m) (c : Bobbin.Script.State m)
variable (u : Word)
local notation "W" => Latch.Script.tape q c
local notation "L" => Latch.Script.word q c
local notation "T" => release program (pack u) W
local notation "X" => seed program (pack u) W

theorem intrinsic {s : Nat} (l : s≤T) (B : Nat) :
    hear program decoder (column (run X s)) B=true ↔
      ∃i,s+B=T+data program i ∧ Latch.Sensor.visible Latch.Script.P L i := by
  obtain ⟨a,z⟩ := armed l
  rw [reload a,z]
  apply exists_congr
  intro n
  exact and_congr (by omega) (active (legal u) (Latch.Script.correct q c)
    (Locator.Probe.long _ _ _) (accepts q c) n)

theorem machine {s : Nat} (l : s≤T) :
    (∃B,hear program decoder (column (run X s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  rw [←(Latch.Script.correct q c).moving]
  constructor
  · rintro ⟨B,k⟩
    obtain ⟨i,_,h⟩ := (intrinsic q c u l B).mp k
    exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨T-s+data program i,(intrinsic q c u l _).mpr ⟨i,by omega,h⟩⟩

theorem recurrent {s : Nat} (l : s≤T) :
    (∀k,∃B,k≤B ∧ hear program decoder (column (run X s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  constructor
  · intro h
    obtain ⟨B,_,k⟩ := h 0
    exact (machine q c u l).mp ⟨B,k⟩
  intro h k
  obtain ⟨i,t,b,_,v⟩ := ((Latch.Script.correct q c).repeated k).mpr h
  have d : i<data program i := (bound program (east program) i).1
  exact ⟨T-s+data program i,by omega,(intrinsic q c u l _).mpr ⟨i,by omega,t,v⟩⟩

theorem train {s : Nat} (l : s≤T) :
    (∃i,∀j,hear program decoder (column (run X s)) (T-s+data program (i+j))=true ↔
      j%40=0) ↔ Halts (Two.step q) (Two.stopped q) c := by
  rw [←Latch.Script.recurring q c]
  apply exists_congr
  intro i
  apply forall_congr'
  intro j
  refine iff_congr ?_ Iff.rfl
  rw [intrinsic q c u l]
  constructor
  · rintro ⟨k,d,h⟩
    have r : data program (i+j)=data program k := by omega
    rcases Nat.lt_trichotomy (i+j) k with g|g|g
    · exact False.elim ((Nat.ne_of_lt (later program (east program) g)) r)
    · rwa [g]
    exact False.elim ((Nat.ne_of_lt (later program (east program) g)) r.symm)
  exact fun h => ⟨_,by omega,h⟩

/-- A single installation handles the entire requested interval.
Only the physical displacement uses the bound. The safety and
recurrence theorems above still hold throughout the infinite run. -/
theorem transport {width h i : Nat} (l : (W).length≤width) (a : (W).length≤i) (k : i≤h) :
    let d := pack (pad program width h u)
    let y := seed program d W
    let e := sent program W i
    let t := arrives program d W i
    e<t ∧ (run y e (↑e-↑t)=false ↔ (Retry.tape program W i).head?=some true) ∧
    (∀j,change y e t e j≠run y e j ↔ j=↑e-↑t) ∧
    (∀r<t,change y e t r 0=run y r 0) ∧ change y e t t 0≠run y t 0 ∧
    ∀s≤release program d W,∀B,hear program decoder (fun j => change y e t (s+j) 0) B=true ↔
      s+B<t ∧ hear program decoder (column (run y s)) B=true := by
  intro d y e t
  have j : e<t := by
    have r := contact (p:=program) u l k
    dsimp only at r
    unfold t e sent arrives release d
    omega
  have r := fun s b => effect (p:=program) (s:=s) (legal (pad program width h u))
    (accepts q c) (Latch.Script.correct q c).ongoing a j b
  obtain ⟨g,v,z,_⟩ := r 0 (Nat.zero_le _)
  exact ⟨j,source ..,g,v,z,fun s b => (r s b).2.2.2⟩

end Fixed

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo
