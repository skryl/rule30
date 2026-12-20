import Rule30.BobbinRelayRailFifteenWords

/-! Certificate for the two-pulse marker transition. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def routeFast : Plan := [
  (3,[warm,hot,hot,warm,cold,hot]),
  (27,[warm,hot,hot,hot,hot,warm,cold,hot,hot]),
  (7,[warm,hot,cold,cold,hot,warm,hot,hot,warm,hot,cold]),
  (3,[hot,warm,hot,warm,cold,hot,hot,warm,hot,cold,hot]),
  (9,[hot,cold,hot,warm,hot,cold,cold,hot,hot,warm,cold,hot]),
  (3,[hot,warm,hot,hot,warm,hot,warm,cold,hot,warm,hot,cold]),
  (27,[cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,hot,warm,hot,warm]),
  (3,[warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot,warm]),
  (27,[hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm,hot,cold,hot,cold,hot]),
  (3,[hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,hot,warm,cold,hot,hot,hot,warm,hot,warm,hot]),
  (27,[warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,hot,warm,hot,warm,hot,warm,hot,warm,hot,warm]),
  (7,[warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot,warm,hot,cold,cold,hot,warm,hot,warm,hot]),
  (3,[warm,hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,hot,warm,hot,warm,cold,hot,hot,warm,cold]),
  (9,[hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot,warm,hot,warm,hot,hot,hot,warm]),
  (3,[cold,cold,hot,warm,hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,hot,warm,hot,cold,hot,cold,cold]),
  (27,[warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,cold,hot,hot]),
  (7,[hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,cold,hot]),
  (3,[hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,warm,hot,warm,cold]),
  (27,[cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,warm,hot,warm,hot]),
  (3,[cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,hot,warm,cold,hot,hot]),
  (9,[hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,warm,hot,hot])]

theorem routeFast_ok :
    verify (pulse15 ++ pulse15 ++ marker) routeFast (word true) marker=true := by
  decide +kernel

theorem tailFast {x : Tape} {n : Nat} (v : Window x n 237 (record true))
    (h : At x n marker) : At x (n+237) (pulse15 ++ pulse15 ++ marker) :=
  proven (s:=routeFast) (w:=word true) h v routeFast_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
