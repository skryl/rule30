import Rule30.TrackAcreBand

/-! Two finite templates suffice for the common early window.
The first uses the transient. All later stations occupy the
same phase of the 12,238-site periodic profile. -/
namespace Rule30.TrackAcre
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound.RelayGate
open TrackRibbon (Group useful focus)
open Rule30.Two.Feedback.Five.Dwell (profile)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3500000

def mask (first a : Bool) :=
  (if first then 0x1deadea4cd3dd5 else 0x55def631d9337d) ^^^ a.toNat

private theorem periodic (i : Nat) (k : Fin 55) :
    profile (origin (i+1)+k.val)=profile (origin 1+k.val) := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := k.isLt
    unfold origin
    rw [index,index]
    rw [profile,profile,if_pos (by omega),if_pos (by omega),Recurrent.ground,Recurrent.ground,
      if_pos (by omega),if_pos (by omega)]
    apply congrArg (Nat.testBit Recurrent.ring)
    apply congrArg Int.toNat
    omega

private theorem cells (i : Nat) (a : Bool) (k : Fin 55) :
    (mask (decide (i=0)) a).testBit k.val=
      (profile (origin i+k.val) ^^ (decide (k.val=0) && a)) := by
  cases i with
  | zero => decide +revert +kernel
  | succ i =>
    rw [periodic,decide_eq_false (by omega)]
    exact (show ∀b : Bool,∀j : Fin 55,(mask false b).testBit j.val=
      (profile (origin 1+j.val) ^^ (decide (j.val=0) && b)) by decide +kernel) a k

theorem split (u v : List Group) (g : Group) (b : Bool) :
    let t := tail (u++g::v) b
    word (u++g::v) b=early 0 (u.map useful) ++ zero (wait u.length) ++
      useful g::true::(early (u.length+1) (v.map useful) ++ t) := by
  rw [word,List.map_append,List.map_cons,joined,List.length_map,Nat.zero_add,early]
  simp only [List.append_assoc,List.cons_append]

theorem panel (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    let x := install gs b
    let n := count gs.length
    Has (run x 274) (site n u.length) 55 (mask (decide (u.length=0)) (useful g)) := by
  let gs := u++g::v
  have r := TrackRibbon.initial (word gs b)
  rw [size] at r
  unfold TrackRibbon.pending at r
  rw [show word gs b=_ from split u v g b] at r
  have l : (early 0 (u.map useful)).length=start u.length := by
    have h := width (u.map useful) 0
    simpa [start] using h
  dsimp only
  intro k h
  have f := band r l k h
  rw [←show word (u++g::v) b=_ from split u v g b] at f
  rw [cells _ _ ⟨k,h⟩,←f]
  dsimp only [focus,TrackRibbon.install,site,install,Fold.letter]
  unfold origin
  apply congrArg (run _ _)
  unfold gs
  omega

end Rule30.TrackAcre
