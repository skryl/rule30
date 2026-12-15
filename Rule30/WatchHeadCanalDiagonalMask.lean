import Rule30.WatchHeadCanalDiagonalPlate

/-! Check all 533 phase differences in parallel per starting column.
Each bit in a mask represents one of the 533 absolute phases.
The masks are checked in the kernel against the defining local rule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

def spin (m d : Nat) := ((m ||| (m <<< 533)) >>> d)%2^533

def chain (m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => m &&& spin (chain m n) 493

def mask : Nat → Nat
  | 0 => 0x80400001061f0139cc0047300840840101e1080064246420e700800086210e1e4e10040246024030c80078080201e419e0201c6040660304070300381041200c8843
  | 2 => 0x1d7e96f7baa9a0ea42135aa847d6b529dada1ad3de8b4a8b5d08bd7dbd695a51a091aaebb4a9f4b54d17da87d2d57a09a21d4ea29eae88f469a8d4bb45ae9a4d5152b4
  | _ => 0x1e7f3ffffcf1c0fc8423ff308fe73e73fcfc1ce7ff1393139e10fe7ffe719ce1c121cff3f931f93f8e27ff07e7f9fc13c41f9fc31f3f11f8f3f0f8ff87cf3c9fe26738

def allowed (d z : Nat) := mask z &&& spin (mask (z ^^^ 1)) d

def edges (d : Nat) : Nat :=
  let a := allowed d 0
  let b := allowed d 1
  let c := allowed d 2
  let e := allowed d 3
  let f := c ||| e
  (a &&& spin (a ||| f) 493) ||| (b &&& spin (b ||| f) 493) |||
    (c &&& spin (b ||| e) 493) ||| (e &&& spin (a ||| c) 493)

def rare (d : Nat) : Nat :=
  if d=52 then 2^439 ||| 2^479 else
  if d=481 then 2^491 ||| 2^531 else
  if d=265 then 2^143 else
  if d=268 then 2^408 else 0


set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem lookup : ∀ z : Fin 4, ∀ i : Fin 533,
    (mask z.val).testBit i.val=possible plate i.val z.val := by decide +kernel

theorem exceptions : ∀ d : Fin 533,
    chain (edges d.val) 20=rare d.val := by decide +kernel

theorem complement : ∀ d : Fin 533,
    chain (bits ^^^ spin bits d.val) 21=0 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
