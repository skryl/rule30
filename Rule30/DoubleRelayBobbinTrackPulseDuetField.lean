import Rule30.DoubleRelayBobbinTrackPulseDuetEdit

/-! Exact simultaneous cones. A site at and after the two singletons
is still in the same Loop-controlled half-line. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
open Packet
set_option Elab.async false

def coil (a b c d : Bool) : Nat → Nat
  | 0 => word a b
  | i+1 =>
    let v := Loop.advance i (coil a b c d i)
    if i=73 then toggle (toggle v 254 d) 82 c else v

variable {x : Row} {a b : Bool}

theorem known (h : Prepared a b x) (c d : Bool) (t : Nat) (l : t≤1342) :
    Has (trial x c d t) 1 (1342-t) (coil a b c d t) := by
  induction t with
  | zero => exact h.2
  | succ t ih =>
    have f := follows x c d
    have g : (Loop.plan false).Installed (trial x c d 0) := h.1
    have z := Loop.tick (ih (by omega)) ((f.actual g t).center)
    rw [show 1342-(t+1)=1342-t-1 by omega,coil]
    by_cases p : t=73
    · subst t
      rw [if_pos rfl,trial,Plan.trial.atDate]
      exact applied z c d
    rw [if_neg p,trial,Plan.trial.next (by omega)]
    exact z

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem chart : ∀a b c d : Bool,
    (coil a b c d 884).testBit 2=(!c) ∧
    (coil a b c d 1334).testBit 2=(c == d) ∧
    (coil a b c d 1340).testBit 1=(!(a && b && (c == d))) := by
  decide +kernel

theorem pins (h : Prepared a b x) (c d : Bool) :
    trial x c d 884 3=(!c) ∧ trial x c d 1334 3=(c == d) :=
  ⟨(known h c d 884 (by decide) 2 (by decide)).symm.trans (chart a b c d).1,
    (known h c d 1334 (by decide) 2 (by decide)).symm.trans (chart a b c d).2.1⟩

theorem late (h : Prepared a b x) (c d : Bool) :
    trial x c d 1340 2=(!(a && b && (c == d))) :=
  (known h c d 1340 (by decide) 1 (by decide)).symm.trans (chart a b c d).2.2

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
