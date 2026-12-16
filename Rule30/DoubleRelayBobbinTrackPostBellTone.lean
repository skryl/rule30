import Rule30.DoubleRelayBobbinTrackPostBellPhase

/-! One raw sensor bit. Every fifth station boundary restores
the low label 10, while all four high labels carry a one at 15. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open HiddenTile.Holly.Home.Sixteen (span code)
set_option Elab.async false

theorem code15 (b : Bool) (m : Nat) :
    15<span (TrackChime.Courier.Sink.state b (5*m)) ∧
    (code (TrackChime.Courier.Sink.state b (5*m))).testBit 15=b := by
  have f : ∀a : Bool,∀i : Fin 4,
      15<span (TrackChime.Courier.Sink.state a (5*i.val)) ∧
      (code (TrackChime.Courier.Sink.state a (5*i.val))).testBit 15=a := by decide +kernel
  have a := f b ⟨m%4,by omega⟩
  dsimp only at a
  unfold TrackChime.Courier.Sink.state at *
  rwa [show 5*(m%4)%4=5*m%4 by omega,show 5*(m%4)%5=5*m%5 by omega] at a

theorem read15 {x : Row} {b : Bool} (g : TrackChime.Courier.Sink.Launch x 0 b) (m : Nat) :
    run x (482+85180*m) 15=b := by
  have h := TrackChime.Cycle.visit (TrackChime.Courier.Sink.landed g) (5*m)
  obtain ⟨l,e⟩ := code15 b m
  have z := h.word 15 l
  rw [←run_add,show TrackChime.Courier.Sink.arrival 0=482 from rfl,
    show 17036*(5*m)=85180*m by omega] at z
  exact z.symm.trans e

theorem report {x : Row} {k : Nat} {u b : Bool}
    (g : Mask.Pin (Post.source x k) (Mask.control k) u b) (l : 0<k) (m : Nat) :
    run x (64360*k+482+85180*m) 15=(u && b) := by
  rw [Nat.add_assoc,run_add]
  exact read15 (Mask.receipt g l) m

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
