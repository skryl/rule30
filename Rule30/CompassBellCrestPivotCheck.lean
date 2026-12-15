import Rule30.HiddenTileDifferenceCode
import Rule30.HiddenTileTurnRun

/-!
A stationary six-zero detector. Two literal data cells and one
generated selector can each be flipped independently at contact.
-/
namespace Rule30.HiddenTile.Difference.Pivot
open Turn (Prefix grow)
open Pace (seam body Piece)

def word (a b : Bool) := 25365 ^^^ (16*a.toNat) ^^^ (2048*b.toNat)
def pad (a b : Bool) := 2^32*word a b+0x55555555
def answer (a b s : Bool) := if s then b else a

def due (a b s f : Bool) :=
  match a,b with
  | false,false => 25
  | false,true => if s ^^ f then 20 else 21
  | true,false => if s ^^ f then 24 else 22
  | true,true => if s || f then 24 else 18

def alt (t : Nat) := if t%2=0 then 0x5555555555555555 else 0xaaaaaaaaaaaaaaaa

def lock (t : Nat) (u : Prefix) :=
  decide (51-t≤u.1 ∧ u.2%2^(51-t)=alt t%2^(51-t))

def active (t : Nat) (u : Prefix) := (u.2 >>> (50-t))%64

def probe (fire : Bool) : Nat → Nat → Prefix → Bool
  | 0,t,u => if fire then decide (56-t≤u.1 ∧ active t u=0) else lock t u
  | n+1,t,u => decide (56-t≤u.1 ∧ active t u≠0) && probe fire n (t+1) (grow u)

def examine (a b s f : Bool) (k v : Nat) :=
  probe (answer a b (s ^^ f)) (due a b s f) 0 (50+k,2^50*(v ^^^ (32*f.toNat))+pad a b)

theorem bound : ∀a b s f,due a b s f≤25 := by decide +kernel
theorem small : ∀a b,pad a b<2^50 := by decide +kernel
theorem idle : ∀a b f,examine a b true f 78 (body Piece.middle 0)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 64000000 in
theorem on_time (a b f : Bool) : ∀i : Fin seam.count,
    examine a b false f (seam.width i.val) (seam.value i.val)=true := by
  cases a <;> cases b <;> cases f <;> decide +kernel

end Rule30.HiddenTile.Difference.Pivot
