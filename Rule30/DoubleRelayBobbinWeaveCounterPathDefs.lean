import Rule30.DoubleRelayBobbinWeaveCounterDefs
import Rule30.DoubleRelayBobbinTrackTypes

/-! A path of one or more authenticated controller steps. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {α : Type} {c : Track.Controller α} {x y z : List α}

structure Move (c : Track.Controller α) (x y : List α) : Prop where
  ready : Track.Ready c x
  step : Track.step c x=y

inductive Path (c : Track.Controller α) : List α → List α → Prop where
  | single {x y} : Move c x y → Path c x y
  | cons {x y z} : Move c x y → Path c y z → Path c x z

theorem Path.trans (a : Path c x y) (b : Path c y z) : Path c x z := by
  induction a with
  | single h => exact .cons h b
  | cons h _ ih => exact .cons h (ih b)

def Safe (c : Track.Controller α) (w : List α) :=
  ∀k,let v := iterateSource (Track.step c) w k
     v≠[] → Track.Ready c v

end Rule30.DoubleRelay.Bobbin.Weave.Counter
