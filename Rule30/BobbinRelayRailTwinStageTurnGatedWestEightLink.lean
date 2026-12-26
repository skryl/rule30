import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicEnable

/-!
Two independent command polarities occupy physical pins 3 and 0
(up to one fixed complement) of a common AND or NAND. The packet
works after any history. The 256-bit masks constrain only the low
byte of a growing register and permit every extension at each step.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
open Plan.Packed Logic
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def eight : Op := ⟨4,false⟩
def first (u : Bool) : Op := ⟨0,u⟩
def second (v : Bool) : Op := ⟨1,v⟩
def last (z : Bool) : Op := ⟨2,z⟩
def packet (u v z : Bool) := [eight,first u,second v,last z]

def a : Nat := 0x4606044646040446064004044604044604060446420404040440040406040446
def b (u : Bool) : Nat :=
  0x10000000101000001000000010001000100000001000000010000000100010 <<< u.toNat
def c (u v : Bool) : Nat :=
  (if u then 0x40000000400000004000000000000000400000004000000040
    else 0x4000400000004000400000000000400040004000000000000000000000004000) <<< v.toNat

theorem reset : Logic.check eight (ones 256) a=ones side := by decide +kernel
theorem one : ∀u : Bool,Logic.check (first u) a (b u)=ones side := by decide +kernel
theorem two : ∀u v : Bool,Logic.check (second v) (b u) (c u v)=ones side := by decide +kernel

def left (w : Nat) (u : Bool) := transfer (first u) (transfer eight w)
def right (w : Nat) (u v : Bool) := transfer (second v) (left w u)

theorem prepared (w : Nat) (u : Bool) : accepts (b u) (left w u)=true :=
  transition (one u) (transition reset (any w))

theorem domain (w : Nat) (u v : Bool) : accepts (c u v) (right w u v)=true :=
  transition (two u v) (prepared w u)

theorem holds (w : Nat) (u : Bool) : (left w u).testBit 0=u := by
  have p : ∀(u : Bool) (i : Fin 256), (b u).testBit i.val=true → i.val.testBit 0=u :=
    by decide +kernel
  rw [←low _ _ (by decide)]
  exact p u ⟨left w u%256,by omega⟩ (prepared w u)

theorem pins (w : Nat) (u v : Bool) :
    (right w u v).testBit 0=v ∧ (right w u v).testBit 3=(!u) := by
  have p : ∀(u v : Bool) (i : Fin 256), (c u v).testBit i.val=true →
      i.val.testBit 0=v ∧ i.val.testBit 3=(!u) := by decide +kernel
  rw [←low _ 0 (by decide),←low _ 3 (by decide)]
  exact p u v ⟨right w u v%256,by omega⟩ (domain w u v)

theorem gate (w : Nat) (u v z : Bool) :
    call (last z) (right w u v%256)=((u && v) ^^ z) := by
  have p : ∀(u v z : Bool) (i : Fin 256), (c u v).testBit i.val=true →
      call (last z) i.val=((u && v) ^^ z) := by decide +kernel
  exact p u v z ⟨right w u v%256,by omega⟩ (domain w u v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
