import Rule30.MovingLinkStage

/-! Two ordinary control bits select a direct return, a return across
a newly repaired link, or permanent quiet. -/
namespace Rule30.MovingLink.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def base := 0xbdeb5e8faf8a94b3e9b253d17ce74a
def word (early late : Bool) :=
  (if late then base ^^^ 2^92 else base) ^^^ (if early then 2^27 else 0)

def payload (late : Bool) :=
  if late then 0xc7c4b06319a5664bcfca0f68c117ce74a
  else 0xc7c4b07db94b5f870ac1c08f2d17ce74a

def flag (late : Bool) := if late then 0x117ce74a else pilot

/-- A diagnostic intervention on a copy of the orbit. -/
def veto (x : Row) (d : Int) : Row := fun j => if j=d+31 then true else x j

variable {x : Row} {d : Int} {late : Bool}

set_option maxHeartbeats 3000000 in
private theorem checks : ∀ a : Bool,
    inspect (lands 145 (payload a)) 53 3 (word false a)=true ∧
    inspect sends 112 3 (word true a)=true := by decide +kernel

theorem direct (h : Loaded x d 239 (word true late)) :
    trace x d 3 112 ∧ Pulse (run x 112) d :=
  h.fires (by decide) (checks late).2

theorem handoff (h : Loaded x d 239 (word false late)) :
    trace x d 3 53 ∧ Loaded (run x 53) (d+41) 145 (payload late) :=
  h.cross (by decide) (by decide) (checks late).1

theorem before (h : Loaded x d 239 (word false late)) : Marked x d :=
  h.take (by decide) (by cases late <;> decide +kernel)

theorem after (h : Loaded x d 239 (word false late)) :
    Loaded (run x 53) (d+41) 31 (flag late) :=
  (handoff h).2.take (by decide) (by cases late <;> decide +kernel)

theorem read (h : Loaded x d 239 (word false late)) :
    run x 53 (d+72)=(!late) := by
  have a := (after h).2 30 (by decide)
  rw [show d+41+1+↑(30:Nat)=d+72 by omega] at a
  rw [←a]
  cases late <;> decide +kernel

end Rule30.MovingLink.Relay
