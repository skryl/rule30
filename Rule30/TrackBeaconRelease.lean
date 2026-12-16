import Rule30.TrackBeaconTapLine

/-! On every tie the unedited row remains silent. Lowering any
one reached high at the pulse crossing leads to an actual report. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Pace
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Tower
open Sentry.Canal.Rivet
set_option Elab.async false

theorem go {x : Row} {j : Int} {bs : List Piece} (a : Hot x j bs) :
    Strip (frame x (ticks bs)) (j-↑(width bs)) 13 mark := by
  have c : Hot x j (bs++[]) := by rw [List.append_nil];exact a
  exact c.travel.word

theorem release (u v : Bits) (k : Nat) (h : (u++true::v).count true=k) :
    let w:=u++true::v
    let t:=Ledger.time u
    let p:=Ledger.site (launch w.length k) u
    let x:=board k w
    ¬Seen x ∧ run x t p=true ∧
      fires (run (Sentry.flip (run x t) p) (cutoff w.length k-3-t)) := by
  dsimp only
  refine ⟨fun a => Nat.lt_irrefl _ (h ▸ (threshold _ _).mp a),tap k u v true,?_⟩
  let w:=u++true::v
  let p:=Ledger.site (launch w.length k) u
  have l : w.length=u.length+(v.length+1) := by simp [w]
  rw [List.count_append,List.count_cons_self] at h
  have z := go (high k u v).resume
  rw [←Ruler.add,ticks,show cost Piece.long=87 by decide,width,show span Piece.long=102 by rfl,
    ticks_append,width_append,Pace.duration,Pace.length,(Balance.plain _).1,
    (Balance.plain _).2.1,Int.sub_add_cancel] at z
  rw [show 12+(87+(714*v.length+17*v.count true+68*reserve w.length k))=
    cutoff w.length k-3-Ledger.time u by unfold cutoff Ledger.time;omega] at z
  apply receipt z <;> unfold launch edge port cutoff Ledger.site Ledger.time <;>
    simp only [List.length_append,List.length_cons] <;> unfold reserve <;> omega

end Rule30.TrackBeacon.Line
