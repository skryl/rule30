import Rule30.LampLoopResult

/-!
Look forward from a transfer of one. Keep twelve positive sites and
allow the next eastern site to vary independently on each tick.
Stop a path when a transfer of one writes a zero at its own source.
-/
namespace Rule30.Quick.LampRenew

open LampNand (transferOf)
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def changes (x : Nat) := transferOf true x && !(Quick.next x).testBit 3

def tick (t x : Nat) := Watched.tick (clock t) x

def children (t x : Nat) :=
  if t%8=0 ∧ changes x=true then []
  else [tick t x % 4096,tick t (x+4096) % 4096]

def pool : Nat → List Nat
  | 0 => (List.range 256).map (fun i => 11+16*i)
  | t+1 => ((pool t).flatMap (children t)).eraseDups

def waiting (x : Nat) := x.testBit 0 && x.testBit 3

theorem held : ∀ i : Fin 8, (pool (8*i.val)).all waiting=true := by decide +kernel

theorem exhausted : pool 57=[] := by decide +kernel

end Rule30.Quick.LampRenew
