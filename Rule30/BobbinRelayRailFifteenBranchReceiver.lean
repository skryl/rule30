import Rule30.BobbinRelayRailFifteenBranch

/-!
A common 102-ray receiver for the period-15 counter. Its inputs have
unequal lengths. A single cold trit suffices to force zero. A fixed
fourteen-trit prefix forces one. Both outputs start with the same
four trits and end in ordinary train profiles.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

def target : Trace := [hot,warm,hot,cold,cold,hot,cold,hot,hot,warm,hot,warm,hot,warm]
def receiver := 0x2fe98cefc7fadb3cbddbee1d83

def clearPath : Plan := [
  (9,[cold,cold,hot]),
  (7,[cold,hot,hot,warm]),
  (3,[warm,hot,warm,hot,warm]),
  (27,[warm,hot,hot,hot,hot,warm]),
  (7,[warm,hot,cold,cold,hot,warm,hot]),
  (7,[warm,cold,cold,hot,hot,warm,hot]),
  (3,[warm,hot,warm,hot,warm,hot,warm,hot]),
  (27,[cold,hot,warm,hot,hot,hot,hot,warm,hot]),
  (3,[hot,cold,cold,hot,hot,warm,cold,hot,hot]),
  (9,[warm,hot,warm,cold,cold,hot,warm,hot,hot])]

def setPath : Plan := [
  (9,[warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,cold,hot,warm,hot,hot]),
  (7,[hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,cold,hot,hot,hot,warm,hot]),
  (3,[cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,hot,hot,warm,cold,hot,hot]),
  (27,[warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm]),
  (7,[warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,cold,cold,hot,warm,hot]),
  (7,[warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,hot,warm,hot]),
  (3,[warm,hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot]),
  (27,[cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm,hot]),
  (3,[hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,hot,warm,cold,hot,hot]),
  (9,[warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,warm,hot,hot])]

theorem clear_ok : verify (lead++marker) clearPath receiver [cold]=true := by
  decide +kernel

theorem set_ok : verify (lead++(pulse15++marker)) setPath receiver target=true := by
  decide +kernel

def code (b : Bool) := if b then target else [cold]

theorem receive {x : Tape} {n : Nat} {b : Bool} (h : At x n (code b))
    (w : Window x n 102 receiver.testBit) : At x (n+102) (lead++train b.toNat) := by
  cases b
  · exact proven (s:=clearPath) (w:=receiver) h w clear_ok
  · exact proven (s:=setPath) (w:=receiver) h w set_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch
