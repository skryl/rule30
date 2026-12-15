import Rule30.HiddenTileRailEffect

/-! Turning a single bit into a regenerated signal. The first
137 sites form a packet. Its two switches are disjoint. Beyond
the 138th bit the certificate permits every continuation. -/
namespace Rule30.HiddenTile.Turn
open Pace

structure Command where
  keep : Bool
  flip : Bool
  deriving DecidableEq

def Command.action (a : Command) (b : Bool) := (b && a.keep) ^^ a.flip

def packet (a : Command) : Nat :=
  0x1762334f58aa28a140bc43b5171c848b2d0 ^^^
  (if a.keep then 0x18000000000000000000000000000000000 else 0) ^^^
  (if a.flip then 0x356e000000000000000000000000000000 else 0)

def tone (t : Nat) : Nat :=
  if t<69 then (0x3999b9983398d8cc396c333336366598db0 >>> (2*t))%4
  else Buffer.idlePair (t-69)

def tip (b : Bool) := if b then Rail.late else seam
def leaf (b : Bool) : Nat := if b then 3 else 21

abbrev Prefix := Nat × Nat

def grow (u : Prefix) : Prefix :=
  let k := u.1
  let v := u.2%2^k
  let w := k-1
  if tick v%2^w=tick (2^k+v)%2^w then (w,tick v%2^w)
  else (k-2,tick u.2%2^(k-2))

def path (u : Prefix) : Nat → Prefix
  | 0 => u
  | t+1 => grow (path u t)

def source (a : Command) (e : Bool) : Prefix := (138,2^137*e.toNat+packet a)

def check (b : Bool) : Nat → Prefix → Bool
  | 0, u => decide (leaf b<(tip b).count ∧
    (tip b).width (leaf b)≤u.1 ∧ u.2%2^(tip b).width (leaf b)=(tip b).value (leaf b))
  | n+1, u => decide (2≤u.1 ∧ u.2%4=tone (68-n)) && check b n (grow u)

theorem small (a : Command) : packet a<2^137 := by
  obtain ⟨k,f⟩ := a
  cases k <;> cases f <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem checked : ∀ k f e, check ((Command.mk k f).action e) 69
    (source ⟨k,f⟩ e)=true := by decide +kernel

def head : Nat → Prefix → Bool
  | 0, u => decide (1≤u.1 ∧ u.2%2=0)
  | n+1, u => decide (2≤u.1 ∧ u.2%4=Buffer.idlePair (8-n)) && head n (grow u)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem arrive : ∀ i : Fin seam.count,
    head 9 (seam.width i.val,seam.value i.val)=true := by decide +kernel

end Rule30.HiddenTile.Turn
