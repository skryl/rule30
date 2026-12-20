import Rule30.BobbinRelayRailFifteenWords

/-! Certificate for the one-pulse marker transition. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def routeSlow : Plan := [
  (3,[warm,hot,hot,warm,cold,hot]),
  (27,[warm,hot,hot,hot,hot,warm,cold]),
  (3,[cold,hot,hot,warm,cold,hot,cold,hot]),
  (9,[warm,cold,cold,hot,warm,hot,warm,hot,warm]),
  (3,[warm,hot,warm,hot,hot,warm,hot,cold,cold]),
  (27,[cold,hot,warm,hot,hot,hot,hot,warm,cold]),
  (3,[hot,cold,cold,hot,hot,warm,cold,hot,cold,hot]),
  (9,[warm,hot,warm,cold,cold,hot,warm,hot,warm,hot,warm]),
  (3,[cold,hot,warm,hot,warm,hot,hot,warm,hot,cold,cold]),
  (27,[hot,warm,cold,hot,warm,hot,hot,hot,hot,warm,cold,hot,hot]),
  (7,[cold,hot,cold,hot,warm,hot,cold,cold,hot,warm,hot,hot,warm,hot]),
  (7,[warm,hot,warm,hot,warm,cold,cold,hot,hot,warm,hot,cold,hot,cold,hot]),
  (3,[hot,cold,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot,cold,hot,hot]),
  (27,[hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm,hot,cold,cold]),
  (7,[warm,hot,cold,hot,cold,hot,warm,hot,cold,cold,hot,warm,hot,cold,hot,cold,hot]),
  (3,[cold,hot,cold,hot,warm,hot,hot,warm,hot,warm,cold,hot,hot,hot,warm,hot,warm,hot]),
  (27,[hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,hot,warm,hot]),
  (3,[hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot]),
  (27,[cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm,hot]),
  (3,[cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,hot,warm,cold,hot,hot]),
  (9,[hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,warm,hot,hot])]

theorem routeSlow_ok :
    verify (pulse15 ++ marker) routeSlow (word false) marker=true := by
  decide +kernel

theorem tailSlow {x : Tape} {n : Nat} (v : Window x n 237 (record false))
    (h : At x n marker) : At x (n+237) (pulse15 ++ marker) :=
  proven (s:=routeSlow) (w:=word false) h v routeSlow_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
