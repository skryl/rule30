import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightForever

/-!
All literal truth-table inputs are admissible. An isolated returned bit survives a long-distance read.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def population : Nat → Nat
  | 0 => 0
  | n+1 => population n + (gate n).toNat

theorem odd : population 64=23 := by decide +kernel

def witness (i : Nat) := ((0x0c0100000400 : Nat) >>> (8*i))%64

theorem essential :
    ∀i : Fin 6,gate (witness i.val)≠gate (witness i.val ^^^ (1 <<< i.val)) := by
  decide +kernel

theorem sample (w k : Nat) : inputs (seed w) 0 k=history w k%64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [inputs,word,pack_bit,show 64=2^6 from rfl,Nat.testBit_mod_two_pow,(orbit (placed w) k).2]

theorem each (w : Nat) (l : w<64) : inputs (seed w) 0 0=w := by
  rw [sample,history,Nat.mod_eq_of_lt l]

/-- The other five pins agree after the long response.
The next physical output transmits the changed bit. -/
theorem isolated :
    inputs (seed 0) 0 705=32 ∧ inputs (seed (2^1024)) 0 705=33 ∧
    site (seed 0) 0 705=false ∧ site (seed (2^1024)) 0 705=true ∧
    site (seed 0) 0 706=false ∧ site (seed (2^1024)) 0 706=true := by
  have e : inputs (seed 0) 0 705=32 ∧ inputs (seed (2^1024)) 0 705=33 := by
    rw [sample,sample]
    decide +kernel
  have p := feedback (wall 0) 705
  have q := feedback (wall (2^1024)) 705
  refine ⟨e.1,e.2,?_⟩
  rw [←p.2,←q.2,p.1,q.1,e.1,e.2]
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
