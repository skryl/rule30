import Rule30.HiddenFollowReturnTable
import Rule30.HiddenFollowLoopRead

/-!
At gate seven the address is a physical contact. On a 65-cell
neighborhood it is also an independent input. The return value
comes back to that exact physical site 47 ticks later.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Forced

def contact (a c : Bool) :=
  Cascade.change (if c then 0x159d6b26d0dac9b43 else 0x159d6b26e75ac9b9d) 47 a

def update (a c : Bool) := !(a ^^ c)

theorem contactBits : ∀ a c,
    (contact a c).testBit 47=a ∧
    (contact a c ^^^ contact (!a) c)=2^47 ∧
    (contact a c ^^^ contact a (!c))=0x3780000de := by decide +kernel

theorem here : ∀ b c, 44+65≤78+(Relay.table b 50).bits ∧
    ((field b c 50 >>> 44)%2^65)=contact true c := by decide +kernel

def returnPath : Bool → Bool → Chart
  | false,false => trace00
  | false,true => trace01
  | true,false => trace10
  | true,true => trace11

set_option maxHeartbeats 3000000 in
theorem returnChecks : ∀ a c, ∀ i : Fin 47, Forced.checked (returnPath a c) i.val=true := by
  decide +kernel

theorem readings : ∀ a c,
    returnPath a c 0=[(65,contact a c)] ∧
    has (returnPath a c 10) 33 (update a c)=true ∧
    has (returnPath a c 13) 31 (!update a c)=true ∧
    has (returnPath a c 37) 7 (!update a c)=true ∧
    has (returnPath a c 47) 0 (update a c)=true := by decide +kernel

end Rule30.HiddenFollow.Loop
