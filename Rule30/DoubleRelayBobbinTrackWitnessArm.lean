import Rule30.DoubleRelayBobbinTrackWitnessFlip

/-! The one-site clock check needs no supplied release date. A first high on the same column starts the generated-command measurements. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Locator.Probe (beginAt east seed)

/-- Locate release by the first one on the same stationary site.
After that, consult just the predetermined pairs of apertures. -/
def hear (p : CTS.Program) (C : Column) (B : Nat) : Bool :=
  (List.range (B+1)).any fun r =>
    beginAt C r && ring p (east p) (fun i => C (r+i)) (B-r)

variable {p : CTS.Program} {w : Word} {s r B : Nat} {C D : Column}

theorem hears :
    hear p C B=true ↔ ∃r≤B,beginAt C r=true ∧
      ring p (east p) (fun i => C (r+i)) (B-r)=true := by
  simp [hear,Nat.lt_succ_iff]

theorem causal (h : ∀i≤B,C i=D i) : hear p C B=hear p D B := by
  apply Bool.eq_iff_iff.mpr
  rw [hears,hears]
  apply exists_congr
  intro r
  apply and_congr_right
  intro l
  rw [Locator.Probe.begin_iff,Locator.Probe.begin_iff,h r l,past (p:=p) (g:=east p) (t:=B-r)
    (C:=fun i => C (r+i)) (D:=fun i => D (r+i)) (fun i j => h _ (by omega))]
  exact and_congr_left' (and_congr_right' (forall_congr' fun i =>
    forall_congr' fun j => by rw [h i (by omega)]))

theorem armed {P v : Word} (l : 1<v.length)
    (h : s≤Queue.stamp (Latch.table P) (Weave.input v)) (B : Nat) :
    let p := Latch.table P
    let C := column (run (seed p (Weave.input v)) s)
    hear p C B=Locator.Probe.hear p C B := by
  apply Bool.eq_iff_iff.mpr
  rw [hears,Locator.Probe.check]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  apply and_congr_right
  intro a
  have e := (Locator.Probe.armed h).mp a
  have z : (fun i => column (run (seed (Latch.table P) (Weave.input v)) s) (r+i))=
      column (field (Latch.table P) (east (Latch.table P)) (Weave.input v)) := by
    funext i
    rw [column,←run_add,←Nat.add_assoc,e,run_add,Locator.Probe.arrived]
    rfl
  rw [z,same l (Locator.Probe.east_le _)]

end Rule30.DoubleRelay.Bobbin.Track.Witness
