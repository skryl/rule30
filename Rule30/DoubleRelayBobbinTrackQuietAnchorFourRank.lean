import Rule30.DoubleRelayBobbinTrackQuietAnchorFourSource

/-! Balanced headers put all four generated words on the same
physical ray. Their initial clock ages have two independent offsets. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false


def span (n : Nat) := 156+12*n
def gap := 2^24

private theorem zeros (n : Nat) :
    (Weave.middle ((List.replicate n false).flatMap (table.write false))).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,Weave.middle,List.flatMap_append,List.length_append]
    change 4+(Weave.middle _).length=_
    rw [ih]
    omega

theorem width (n : Nat) (z a b : Bool) :
    (Weave.middle ((data n z a b).flatMap (table.write false))).length=108+4*n := by
  have l : (Weave.middle ((header z a b).flatMap (table.write false))).length=108 := by
    cases z <;> cases a <;> cases b <;> rfl
  rw [data,List.flatMap_append,Weave.middle,List.flatMap_append,List.length_append]
  exact congr (congrArg Nat.add l) (zeros n)

theorem rank (n : Nat) (z a b : Bool) :
    Station.horizon source (packet n z a b) 1=span n := by
  let w := packet n z a b
  have g : arrival source w 1=w.length :=
    (boundary source w 0).2.trans (Nat.zero_add _)
  have e : (line source w (arrival source w 1)).length=108+4*n := by
    rw [line,reached,Code.epoch]
    change (Code.pass (Weave.start table (false,data n z a b))).tape.length=_
    rw [Weave.first]
    exact width _ _ _ _
  change arrival source w (1+1)=_
  rw [(boundary source w 1).2,e,g,show w.length=8*(6+n) from size _ _ _ _]
  unfold span
  omega

theorem generated (n : Nat) (z a b : Bool) :
    line source (packet n z a b) (span n)=Weave.input (output z a b) := by
  rw [←rank n z a b]
  exact (at_round table (data n z a b) 1).trans
    (congrArg Weave.input (steady n z a b 0))

theorem marker (n : Nat) (z a b : Bool) :
    let w := packet n z a b
    pulse source w.length (board w) 1 1=true ↔ a=true ∧ b=z := by
  dsimp only
  have e := exact_x table (data n z a b) 1 1
  rw [steady] at e
  change pulse _ _ _ _ _=decide (output z a b=[]) at e
  exact (congrArg (·=true) e).to_iff.trans (decide_eq_true_iff.trans (none _ _ _))

theorem ages (n : Nat) (z a b : Bool) :
    age 0 (packet n z a b)=age 0 (packet n z false false)+510*(a.toNat+gap*b.toNat) := by
  cases z <;> cases a <;> cases b <;>
    simp [age,packet,data,header,head_byte,gap] <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
