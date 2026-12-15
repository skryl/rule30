import Rule30.HiddenTileDifferenceCode
import Rule30.HiddenTileTurnRun

/-!
One fixed alarm. A timely pulse enables the first entry of a
two-bit table. An idle contact enables the second entry.
-/
namespace Rule30.HiddenTile.Difference.Gate
open Turn (Prefix grow)
open Pace (seam body Piece)

def word (a b : Bool) :=
  match a,b with
  | false,false => 65843
  | false,true => 66901
  | true,false => 33589
  | true,true => 233207

def pad (a b : Bool) := 2^32*word a b+0x55555555

def alt (t : Nat) := if t%2=0 then 0x5555555555555555 else 0xaaaaaaaaaaaaaaaa

def lock (t : Nat) (u : Prefix) :=
  decide (61-t≤u.1 ∧ u.2%2^(61-t)=alt t%2^(61-t))

def active (t : Nat) (u : Prefix) := (u.2 >>> (53-t))%512

def probe (fire : Bool) : Nat → Nat → Prefix → Bool
  | 0,_,_ => false
  | n+1,t,u =>
    (!fire && lock t u) || (decide (62-t≤u.1) &&
      (if active t u=mark then fire else probe fire n (t+1) (grow u)))

def split (a b : Bool) : Nat → Nat → Nat → Bool
  | 0,k,v => probe a 32 0 (50+k,2^50*v+pad a b)
  | f+1,k,v => probe a 32 0 (50+k,2^50*v+pad a b) ||
      (split a b f (k+1) (v%2^k) && split a b f (k+1) (2^k+v%2^k))

theorem small : ∀a b,pad a b<2^50 := by decide +kernel

theorem idle : ∀a b,probe b 32 0 (128,2^50*body Piece.middle 0+pad a b)=true := by
  decide +kernel

def accepts (a b : Bool) := ∀i : Fin seam.count,
  split a b 9 (seam.width i.val) (seam.value i.val)=true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 65000000 in
theorem on_time (a b : Bool) : accepts a b := by
  cases a <;> cases b <;> unfold accepts <;> decide +kernel

end Rule30.HiddenTile.Difference.Gate
