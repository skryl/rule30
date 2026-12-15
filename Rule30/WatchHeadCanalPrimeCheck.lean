import Rule30.WatchHeadCanalPrime

/-! Retain sixteen low bits and admit a fresh arbitrary seventeenth
bit at each step. This checks a full classification of the five
receiver inputs in the priming context. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
open Packet Plan.Packed

def step16 (t z : Nat) (a : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 16 z a.toNat)) 1%2^16

def next (t : Nat) (s : List Nat) :=
  (s.flatMap fun z => [step16 t z false,step16 t z true]).eraseDups

def verify (accept : Nat → Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0,t,s => s.all (accept t)
  | k+1,t,s =>
    (s.all (fun z => clock t || !z.testBit 0)) && verify accept k (t+1) (next t s)

def locked (t z : Nat) := sleeps t z
def hot (t z : Nat) := (!clock t) && z.testBit 0
def packWord (j : Nat) := 0x3003+8*j

def fast := [1,3,5,13,15,21,29]
def slow := [19,31]
def later := [7,11,23,27]

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem short : verify locked 9 4 (fast.map packWord)=true := by decide +kernel
theorem long : verify locked 22 4 (slow.map packWord)=true := by decide +kernel
theorem trip : verify hot 20 4 (later.map packWord)=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
