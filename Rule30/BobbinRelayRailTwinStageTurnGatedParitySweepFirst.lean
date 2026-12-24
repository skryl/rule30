import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepPath

/-!
The first detected mismatch is exactly the split ray. No stopping count is supplied.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {p : Bool} {r q w i v j : Nat}

theorem same (h : Contrast.Live x r) (g : Split (cycle r) (cycle p.toNat) q)
    (e : ray v+j<q) (b : j<5) :
    window x (date (endAt r) v) (position (site (endAt r) (Head.front p)) p v) j=
      (key p (bounded v).val).testBit j := by
  rw [snapshot _ _ _ _ j b]
  have u := sample (q:=ray v+j) (w:=v) (d:=0) h (by omega) (by decide)
  rw [Nat.add_zero,Nat.add_zero] at u
  rw [u,(g.steps (49+v)).same _ e]
  exact pattern p v j b

theorem found (h : Contrast.Live x r) (g : Split (cycle r) (cycle p.toNat) (ray w+i))
    (l : i<5) : Alarm x (endAt r) (site (endAt r) (Head.front p)) p w i := by
  constructor
  · intro v e
    apply stays
    intro j f
    exact same h g (by unfold ray;omega) f
  apply selects _ _ _ l
  · intro j f
    exact same h g (by omega) (by omega)
  rw [snapshot _ _ _ _ i l]
  have z := sample (q:=ray w+i) (w:=w) (d:=0) h (by omega) (by decide)
  rw [Nat.add_zero,Nat.add_zero] at z
  rw [z]
  change _≠(key p (min w 10)).testBit i
  rw [←pattern _ _ _ l]
  exact (g.steps (49+w)).head

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
