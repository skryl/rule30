import Rule30.DoubleRelayBobbinTrackPostFlashPin
import Rule30.PentaMatchPlateAlarm

/-! The common Match plate has an unconditional recurrent response on
the halt input, silenced by a single flip of its generated contact bit.
The live input uses the same numerical shield hypothesis as FLARE_THREE. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Three
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta.Match (raw)
open Penta.Match.Plate (row LockCheck)
open Inverter.Chain (Witness)
set_option Elab.async false
set_option maxRecDepth 1024

theorem mounted (b : Bool) : Armed (row b) (site 0) := Inverter.Chain.armed ..

theorem event (t : Nat) : begins (row false) t ↔ 6313412=t := by
  rw [exact (mounted false),Penta.Match.Plate.high]

theorem positive (cut : Nat) :
    ∃t,cut≤t ∧ alarm (run (row false) t)=true ∧
      (if cut≤6313412 then t=6313412 else 2*(t-cut)≤cut-6313412+158) :=
  bound (mounted false) ((event 6313412).mpr rfl) cut

theorem shared (h : LockCheck) (b : Bool) (cut : Nat) :
    (∃t,cut≤t ∧ alarm (run (row b) t)=true) ↔ Halts CTS.next CTS.halted (Penta.Match.initial b) := by
  rw [recurring (mounted b),←Column.equivalence (mounted b),Penta.Match.Plate.alarm h]

/-- One perturbation at the generated singleton. Elapsed time zero is
the intervention tick. -/
def edited (b : Bool) := Quiet.Beam.veto (row b) 97120 3108149

private theorem early (b : Bool) (t : Nat) (e : t<3) :
    alarm (run (edited b) t)=false := by
  have eq (i : Int) (l : i≤2) : run (edited b) t i=run (row b) (97120+t) i := by
    rw [run_add]
    apply light_cone
    intro j _ w
    rw [edited,Quiet.Beam.veto,if_neg (by omega)]
  have q : alarm (run (row b) (97120+t))=false := by
    have h := Inverter.Chain.quietBefore (raw false) (raw b) 97120 97081 3
      (u:=97120+t) (by omega)
    change Base (run (row b) (97120+t)) _ _ at h
    rw [alarm,h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
    rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl|rfl|rfl <;> decide +kernel
  rw [alarm,eq _ (by decide),eq _ (by decide),eq _ (by decide),eq _ (by decide)]
  exact q

theorem cleared (t : Nat) : alarm (run (edited false) t)=false := by
  by_cases e : t<3
  · exact early false t e
  have h := reverses (raw false) 97120 97081 3 0
  rw [Penta.Match.same] at h
  have eq : edited false=Inverter.Chain.changed (raw false) 97120 97081 3 := by
    rw [edited,Penta.Match.Plate.row,Inverter.Chain.reference,Inverter.Chain.changed,
      show Inverter.Chain.place 97120 3=3108149 by decide +kernel]
  rw [eq]
  apply Bool.eq_false_iff.mpr
  intro v
  rw [show t=3+(t-3) by omega] at v
  exact (by decide : Inverter.Chain.swap false 3≠false) (h.mp ⟨_,Nat.zero_le _,v⟩)

theorem locked {x : Row} {j : Int} (w : Witness x j) (l : 147≤j) (p : (57-j)%13=12)
    (t : Nat) : alarm (run x t)=false := by
  let n := (((j-19)/13)%11).toNat
  have q (i : Int) (g : i<j) : x i=bit (47+(i-site n)) := by
    rw [w.1 _ g]
    exact same (by unfold n site; omega)
  have a : site n+3<j := by unfold n site; omega
  have d : Armed x (site n) := by
    refine ⟨fun i k => q i (by omega),?_⟩
    open Center.Reverse in
      rw [word,word,word,word,word,q _ (by omega),q _ (by omega),q _ (by omega),q _ (by omega),
        show site n-site n=0 by omega,show site n+1-site n=1 by omega,
        show site n+1+1-site n=2 by omega,show site n+1+1+1-site n=3 by omega]
    decide
  exact quiet d (w.quiet (by omega) p) t

theorem guarded (h : LockCheck) (t : Nat) : alarm (run (edited true) t)=false := by
  by_cases e : t<3
  · exact early true t e
  rw [show t=3+(t-3) by omega,run_add]
  exact locked (Penta.Match.Plate.remainsLocked h) (by decide) (by decide) _

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Three
