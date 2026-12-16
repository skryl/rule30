import Rule30.ForwardLoomBraidBell110DockData

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

def tick (w : Nat) (q : Nat) (z : Nat) := Plan.Packed.update 1 (join 1 w z q)

def fence (f : Nat → Nat) (w e : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | _,_,z,_,0 => agree w z e
  | a,i,z,u,t+1 =>
    ((z.testBit i) == (u.testBit 0)) && fence f w e (a+1) (i-1) (tick w (f a) z) (u>>>1) t

def probe : Nat → Nat → Nat → Nat → Bool
  | _,_,_,0 => true
  | i,z,u,t+1 =>
    ((z.testBit i) == (u.testBit 0)) && probe (i-1) (Plan.Packed.update 1 z) (u>>>1) t

def check : List Op → Nat → Nat → Nat → Nat → Bool
  | [],w,i,z,_ => (w==60) && (i==0) && agree 60 z finish
  | o::os,w,i,z,u =>
    decide (o.width≤w ∧ o.ticks≤i ∧ i+o.ticks≤w) &&
    agree o.width (z>>>(w-o.width)) o.bits &&
    probe i z u o.ticks &&
    check os (w-o.width) (i-o.ticks) (evolve z o.ticks) (u>>>o.ticks)

def spacer : Op := ⟨640,1280,0,640⟩
def asOps (q : List Nat) := q.map Holly.command
def keys (c : Holly.Code) := c.flatMap (fun k => asOps (Holly.cmds k))
def program :=
  asOps Home.land ++
  keys (operations (Home.control (lift previous))) ++
  [inward,Bell110.send,Bell110.receive,outward] ++ asOps Home.send ++ [spacer]

def upper := Home.pair 5785
def lower := Home.clock

def control : List Op → Row → Row
  | [],y => y
  | o::os,y => o.load (control os y)
def Safe (ops : List Op) := ∀o ∈ ops,o.Safe

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
