import Rule30.DoubleRelayBobbinTrackPostSeamColumn
import Rule30.DoubleRelayBobbinTrackPostSeamResult

/-! Every Resume flight has this first rising difference, even with
both inputs low. The finite cone used to mount the next flight
preserves all of the comparison. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open Resume (Record Board)
open TagRelay.Apex.Fixed (baseline)
open HiddenTile.Ivy.Fifo (Word)
set_option maxRecDepth 1750

def heard (d : Record) (x : Row) :=
  ∀t≤14038,run x (d.landing+t) (-884)=(baseline t ^^ decide (t=14038))

def alarm (d : Record) := d.landing+14038

theorem arrival (d : Record) : alarm d=d.receipt+14520 := by
  unfold alarm Record.landing
  omega

theorem rawHigh {d : Record} {x : Row} (a : heard d x) :
    run x (alarm d) (-884)=true := by
  have f := a 14038 (Nat.le_refl _)
  rw [off,decide_eq_true rfl] at f
  exact f

theorem preserved {x y : Row} {d : Record} (h : heard d x) (f : ∀j≥d.west,x j=y j) :
    heard d y := by
  intro t l
  rw [←d.transfer f _ _ (by unfold Record.west Record.stop Record.range;omega)]
  exact h t l

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem anchored (a : Board P w) (i n : Nat) :
    let u := Resume.commit h a i n
    heard u.log u.board.x := by
  let d := a.order i n
  let v := Resume.permit a.clock P w i
  have l := a.positive i n h
  have g := Mask.receipt (Mask.ready a.x d.date d.hops v) l
  intro _ t r
  change run (Mask.row a.x d.date d.hops v) (d.landing+t) (-884)=_
  rw [Resume.Record.landing,Resume.Record.receipt,Nat.add_assoc,Nat.add_assoc,run_add,run_add]
  exact column g t r

theorem each (n : Nat) : heard (Resume.log h n) (Resume.part h n).x := by
  cases n
  · exact anchored h _ _ _
  · exact anchored h _ _ _

theorem every (n : Nat) : heard (Resume.log h n) (Resume.row h) :=
  preserved (each h n) (Resume.fixed h n)

theorem high (n : Nat) :
    run (Resume.row h) (alarm (Resume.log h n)) (-884)=true :=
  rawHigh (every h n)

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
