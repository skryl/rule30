import Rule30.QuickRelayPhase

/-!
A sender, a distant pair and a receiving cell. Six Boolean
parameters cover the three initial cells, the OR latch, the sender
latch and the return latch. No intervention is needed when these
three latches keep the values computed by the actual orbit.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay.Far
open Return (Safe start half)

def panel (v u w : Bool) :=
  seed v ||| (1 <<< 164) ||| (u.toNat <<< 171) ||| (w.toNat <<< 172)

def packet (v u w q : Bool) := update (panel v u w) 7 165 q 1
def gate (v u w q a : Bool) := update (packet v u w q) 155 72 a 5
def result (v u w q a b : Bool) := update (gate v u w q a) 106 50 b 6

def when (v u w q a b : Bool) : Nat :=
  if v then
    if q then
      if a then (if b then 573 else 613) else (if b then 485 else 445)
    else if a then (if b then 485 else 445) else (if b then 589 else 445)
  else if q then
    if a then (if b then 541 else if u||w then 709 else 773)
    else (if b then 437 else 493)
  else if a then (if b then 533 else 437)
  else (if b then (if u then 573 else 613) else 429)

def arrive (v u w q a : Bool) := when v u w q a (nand a q)
def due (v u w : Bool) := arrive v u w (u||w) v

theorem times : ∀ v u w q a b : Bool, 429≤when v u w q a b ∧ when v u w q a b≤773 := by decide

theorem duration (v u w q a : Bool) : 429≤arrive v u w q a ∧ arrive v u w q a≤773 :=
  times _ _ _ _ _ _

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

theorem boot : ∀ v u w : Bool,
    Safe (panel v u w) ∧ test (panel v u w) (due v u w) (nand v (u||w))=true ∧
    (half (panel v u w) 7).testBit 165=(u||w) := by decide +kernel

theorem forward : ∀ v u w q : Bool,
    Safe (packet v u w q) ∧ test (packet v u w q) (arrive v u w q v-8) (nand v q)=true ∧
    (half (packet v u w q) 155).testBit 72=v ∧
    alike (half (packet v u w q) 136) (half (packet false false false false) 136) 140 24=true :=
  by decide +kernel

theorem combine : ∀ v u w q a : Bool,
    Safe (gate v u w q a) ∧ test (gate v u w q a) (arrive v u w q a-168) (nand a q)=true ∧
    (half (gate v u w q a) 106).testBit 50=nand a q ∧
    alike (gate v u w q a) (gate false false false false false) 4 112=true := by decide +kernel

theorem respond : ∀ v u w q a b : Bool,
    Safe (result v u w q a b) ∧ test (result v u w q a b) (when v u w q a b-280) b=true :=
  by decide +kernel

end Rule30.Quick.Dispatch.Feed.Relay.Far
