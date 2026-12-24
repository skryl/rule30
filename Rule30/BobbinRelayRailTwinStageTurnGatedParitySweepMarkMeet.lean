import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkLock

/-!
The guide can be consulted only at exact coincidence. Any earlier split in the same five-cell group has priority.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Only a locked guide at the exact scan position can be seen.
Its five-symbol alphabet is the offset in that group. -/
def localFlag (z : Int) (g : Int × Mode) : Option Nat :=
  if z=g.1 then
    match g.2 with
    | .search _ => none
    | .carry i => some i.val
  else none

def decideAt : Option Nat → Option Nat → Option Bool
  | none, none => none
  | some _, none => some false
  | none, some _ => some true
  | some j, some i => some (decide (i≤j))

def flag (x : Row) (t : Nat) (z : Int) (p : Bool) (v : Nat) :=
  localFlag (position z p v) (guide x (date t v))
def answer (x : Row) (t : Nat) (z : Int) (p : Bool) (v : Nat) :=
  decideAt (test x t z p v) (flag x t z p v)

def Reports (x : Row) (t : Nat) (z : Int) (p : Bool) (w : Nat) (b : Bool) :=
  (∀v<w,answer x t z p v=none) ∧ answer x t z p w=some b

variable {x : Row} {w i F q v t r : Nat} {p : Bool}

theorem contact (h : Base x) (l : i<5) (e : sight w<t) (p : Bool) (v : Nat) :
    flag (change x (ray w+i)) t (site t (Head.front p)) p v=
      if v=w then some i else none := by
  have a := alignedAt t p v 0
  rw [Int.natCast_zero,Int.sub_zero,Nat.add_zero] at a
  rw [flag,localFlag,follow h l (by unfold date;omega),a]
  dsimp only
  by_cases k : v=w
  · subst v
    simp [slot,Nat.mod_eq_of_lt l]
  rw [if_neg (by unfold site ray;omega),if_neg k]

theorem copied (l : i<5) (u : ray v+i<F) :
    Sweep.window (change x F) (date t v) (position (site t (Head.front p)) p v) i=
      Sweep.window x (date t v) (position (site t (Head.front p)) p v) i := by
  rw [snapshot _ _ _ _ _ l,lower _ _ u,snapshot _ _ _ _ _ l]

theorem unchanged (b : Contrast.Live x r)
    (g : Split (cycle r) (cycle p.toNat) q)
    (l : i<5) (u : ray v+i<F) (k : ray v+i<q) :
    Sweep.window (change x F) (date (endAt r) v) (position (site (endAt r) (Head.front p)) p v) i=
      (key p (bounded v).val).testBit i :=
  (copied l u).trans (Sweep.same b g k l)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark
