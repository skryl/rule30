import Rule30.CanalAncestryTest

/-! Check all positions one through ten east of a closed station.
A candidate position survives a tick only if it emits the requested bit.
Two more tracked sites and a fresh eastern bit give a finite certificate. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Vertical
open Plan.Packed

def code : Nat := 0xa41

def filterBits (v z m : Nat) := m &&& (if v.testBit 0 then z else z ^^^ 1023)

def next (t z : Nat) (a : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 13 z a.toNat)) 1 % 8192

def remove : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,m,_ => m==0
  | k+1,t,z,m,v =>
    let f := filterBits v z m
    f==0 || (remove k (t+1) (next t z false) f (v >>> 1) &&
              remove k (t+1) (next t z true) f (v >>> 1))

private def phase (p : Nat) :=
  ∀ z∈safe p, ∀ a∈[0,1,2,3], remove 11 p (join 1 11 z a) 1023 code=true

/- Keep the finite checks separate to limit peak kernel memory. -/
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000
private theorem at0 : phase 0 := by unfold phase; decide +kernel
private theorem at1 : phase 1 := by unfold phase; decide +kernel
private theorem at2 : phase 2 := by unfold phase; decide +kernel
private theorem at3 : phase 3 := by unfold phase; decide +kernel
private theorem at4 : phase 4 := by unfold phase; decide +kernel
private theorem at5 : phase 5 := by unfold phase; decide +kernel
private theorem at6 : phase 6 := by unfold phase; decide +kernel
private theorem at7 : phase 7 := by unfold phase; decide +kernel
private theorem at8 : phase 8 := by unfold phase; decide +kernel
private theorem at9 : phase 9 := by unfold phase; decide +kernel
private theorem at10 : phase 10 := by unfold phase; decide +kernel
private theorem at11 : phase 11 := by unfold phase; decide +kernel
private theorem at12 : phase 12 := by unfold phase; decide +kernel

theorem removed : ∀ p : Fin 13, ∀ z∈safe p.val, ∀ a∈[0,1,2,3],
    remove 11 p.val (join 1 11 z a) 1023 code=true := by
  intro p
  change phase p.val
  rcases show p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 ∨ p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 ∨ p.val=8 ∨ p.val=9 ∨ p.val=10 ∨ p.val=11 ∨ p.val=12 by omega with
    h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12

end Vertical
end Rule30.Coupler
