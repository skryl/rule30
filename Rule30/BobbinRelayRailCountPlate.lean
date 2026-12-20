import Rule30.BobbinRelayRailCountWindow

/-!
The 36-ray count instruction. The seven known incoming trits 1202002
cause 0212020 and return the entire plate. The final incoming 120202
cause 021202 and leave a different plate. Its last nine outputs are
fixed for every possible remaining arrival.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def plate : Tape := (0x30f4c3d30 : Nat).testBit
def endPlate : Tape := (0xd30f4c3d2 : Nat).testBit

def pulse : Trace := [cold,hot,warm,hot,cold,hot,cold]
def pair : Trace := [cold,hot]
def loopIn : Trace := [warm,hot,cold,hot,cold,cold,hot]
def lastIn : Trace := [warm,hot,cold,hot,cold,hot]
def lastOut : Trace := [cold,hot,warm,hot,cold,hot]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem loopTable :
    walk loopIn plate 36=pulse ∧
    ∀ i : Fin 36,fillTrace loopIn plate i.val=plate i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem endTable :
    walk lastIn plate 36=lastOut ∧
    ∀ i : Fin 36,fillTrace lastIn endPlate i.val=plate i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem slices :
    Cuts 32 0xd30f4c3d2 cold 0x30f4c3d2 ∧
    Cuts 28 0x30f4c3d2 cold 0xf4c3d2 ∧
    Cuts 24 0xf4c3d2 hot 0xf4c3d2 ∧
    Cuts 20 0xf4c3d2 warm 0x4c3d2 ∧
    Cuts 16 0x4c3d2 hot 0xc3d2 ∧
    Cuts 12 0xc3d2 cold 0x3d2 ∧
    Cuts 8 0x3d2 hot 0xd2 ∧
    Cuts 4 0xd2 cold 0x2 ∧
    Cuts 0 0x2 hot 0 := by
  decide +kernel

variable {x : Tape} {n : Nat}

theorem finish (h : Window x n 36 endPlate) :
    trace x (n+36) 9=cold::(pulse++[hot]) := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := slices
  exact h.peel a fun h => h.peel b fun h => h.peel c fun h =>
    h.peel d fun h => h.peel e fun h => h.peel f fun h =>
    h.peel g fun h => h.peel i fun h => h.peel j fun _ => rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
