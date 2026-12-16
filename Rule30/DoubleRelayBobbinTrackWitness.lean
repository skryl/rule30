import Rule30.DoubleRelayBobbinTrackWitnessArm

/-! A fixed single-column decoder with no external cyclic-tag execution. On each generated command, a single intervention on the stationary column flips the corresponding later moving bit and cuts off the entire original calendar of subsequent reports. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

/-- Each post-input aperture controls a later physical command bit,
via the very same perturbation that changes the stationary stream. -/
theorem physical {p : CTS.Program} {g i : Nat} {w : Word}
    (h : g≤(Queue.panel p).P) (l : w.length≤i) (v : Retry.tape p w i≠[]) :
    ∃t,Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) i t ∧
      let d := apertureAt p g i
      let u := inspectAt p i t
      let x := field p g w
      d<u ∧ (run x u (↑u-↑d)=false ↔ (Retry.tape p w i).head?=some true) ∧
        edited x d u (↑u-↑d)≠run x u (↑u-↑d) := by
  obtain ⟨t,o⟩ := Contact.opens (p:=p) (w:=w) (n:=i) v
  have z := soon o v l h
  exact ⟨_,o,z,reading o g,eastward _ (Nat.le_of_lt z)⟩

namespace Fixed

open Latch.Script (program board)
open Locator.Fixed (raw)
variable {m : Nat} (q : Bobbin.Script.Table m) (c : Bobbin.Script.State m)
local notation "W" => Latch.Script.tape q c
local notation "T" => Queue.stamp program W
local notation "X" => board q c
local notation "D" => List.length (Queue.data program)

theorem every (t : Nat) :
    ring program 0 (column X) t=true ↔ ∃i,Contact.sensor D X i t := by
  have h := same (P:=Latch.Script.P) (v:=Latch.Script.word q c)
    (Locator.Probe.long _ _ _) (g:=0) (Nat.zero_le _) t
  have d : field (Latch.table Latch.Script.P) 0 (Weave.input (Latch.Script.word q c))=X := by
    funext i
    simp [field,Origin.place,Latch.Script.board,Latch.Script.encoding,Latch.Script.program,
      Latch.Script.tape]
  rw [d] at h
  exact (congrArg (·=true) h).to_iff.trans (Locator.Fixed.every q c t)

theorem intrinsic {s : Nat} (e : s≤T) (B : Nat) :
    hear program (column (run (raw q c) s)) B=true ↔
    T≤s+B ∧ ∃i,Contact.sensor D X i (s+B-T) := by
  have a := armed (P:=Latch.Script.P) (v:=Latch.Script.word q c)
    (Locator.Probe.long _ _ _) e B
  exact (congrArg (·=true) a).to_iff.trans (Locator.Fixed.intrinsic q c e B)

theorem machine {s : Nat} (e : s≤T) :
    (∃B,hear program (column (run (raw q c) s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  rw [←Locator.Fixed.accepted q c e]
  exact exists_congr (fun B => (intrinsic q c e B).trans
    (Locator.Fixed.intrinsic q c e B).symm)

theorem recurrent {s : Nat} (e : s≤T) :
    (∀k,∃B,k≤B ∧ hear program (column (run (raw q c) s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  rw [←Locator.Fixed.unbounded q c e]
  exact forall_congr' (fun _ => exists_congr (fun B => and_congr_right'
    ((intrinsic q c e B).trans (Locator.Fixed.intrinsic q c e B).symm)))

theorem cut {i : Nat} (h : (Latch.Script.tape q c).length<i) :
    let d := apertureAt program 0 i
    (∃t,Contact.Open program.size D X i t ∧
      let u := inspectAt program i t
      d<u ∧ (run X u (↑u-↑d)=false ↔ (Retry.tape program W i).head?=some true) ∧
        edited X d u (↑u-↑d)≠run X u (↑u-↑d)) ∧
    ∀t,ring program 0 (column X) t=true →
      (ring program 0 (stream X d) t=true ↔ rank program t≤i) := by
  have f : field program 0 W=X := by
    funext j
    simp [field,Origin.place,Latch.Script.board,Latch.Script.encoding]
  have b := physical (p:=program) (w:=W) (g:=0) (Nat.zero_le _) (Nat.le_of_lt h)
    ((Latch.Script.correct q c).ongoing i)
  rw [f] at b
  refine ⟨b,fun t z => ?_⟩
  rw [←f] at z
  have y := cutoff (p:=program) (w:=W) (g:=0) Latch.Script.eight z h
  rwa [f] at y

end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Witness
