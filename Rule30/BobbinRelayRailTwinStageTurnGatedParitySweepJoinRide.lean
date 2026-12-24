import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinTrack

/-!
The observer's actual path through the first differing ray and its entire continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {t w i v r : Nat} {p c : Bool}

theorem running (h : Head.Front x (-951) t p c)
    (a : Alarm x t (cursor x t) p w i) (e : v≤w) :
    reader x (date t v)=(position (cursor x t) p v,.sweep p (bounded v)) := by
  induction v with
  | zero => exact ready h
  | succ v ih =>
    rw [show date t (v+1)=date t v+1 by unfold date;omega,reader,ih (by omega)]
    change
      (position (cursor x t) p v+(scan p (bounded v) (test x t (cursor x t) p v)).1,
        (scan p (bounded v) (test x t (cursor x t) p v)).2)=_
    rw [a.1 _ e,Sweep.finite,(Sweep.speed (cursor x t) p v).2,scan]
    rfl

theorem ride (h : Head.Front x (-951) t p c)
    (a : Alarm x t (cursor x t) p w i)
    (k : cursor x t=site t (Head.front p))
    (e : date t w<r) :
    reader x r=(site r (ray w+i),.ride) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show date t w+1≤r by omega)
  induction s with
  | zero =>
    rw [Nat.add_zero,reader,running h a (Nat.le_refl _)]
    change
      (position (cursor x t) p w+(scan p (bounded w) (test x t (cursor x t) p w)).1,
        (scan p (bounded w) (test x t (cursor x t) p w)).2)=_
    rw [a.2,k,scan]
    have v := alignedAt t p w i
    exact Prod.ext (by dsimp only;unfold site at *;omega) rfl
  | succ s ih =>
    rw [←Nat.add_assoc,reader,ih (by omega)]
    exact Prod.ext (by dsimp only [control];unfold site;omega) rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
