import Rule30.CouplerStripeRiseSeekPins

/-! A single fixed high in any later gap protects the silent
00 input against arbitrary finite payloads farther west. All
four input choices use the same guard, phase and payload. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def mount (i j : Int) (e : Nat) (u z : Bool) (data : Row) : Row := fun k =>
  if j<k then load i e u z false k else if k=j then true else data k

def Finite (data : Row) := ∃b,∀k,k<b → data k=false

variable {m n e : Nat} {i j : Int} {u z : Bool} {data : Row}

theorem mounted (v : j<i-1) (e : Nat) (u z : Bool) (data : Row) :
    Pins (mount i j e u z data) i e u z := by
  have p := pins i e u z false
  constructor
  · intro k l
    rw [mount,if_pos (by omega),p.head _ l]
  · rw [mount,if_pos (by omega),p.first]
  rw [mount,if_pos v,p.second]

theorem finite (i j : Int) (e : Nat) (u z : Bool) (f : Finite data) :
    Pivot.Edge (mount i j e u z data) := by
  obtain ⟨b,h⟩ := f
  apply Flow.boundedEdge (m:=min j b) _ (j-min j b).toNat
  · rw [show min j b+↑(j-min j b).toNat=j by omega]
    simp [mount]
  intro k v
  rw [mount,if_neg (by omega),if_neg (by omega),h k (by omega)]

theorem empty (h : Setup m i e) (v : j<i-1) (data : Row) :
    Diff (mount i j e false false data) (right seed e) j := by
  have d := h.rank.depth
  constructor
  · intro k l
    rw [mount,if_pos (by omega),load]
    split
    · rfl
    rw [low h.phase (by omega)]
    simp
  simp [mount,low h.phase (i:=j) (by omega)]

theorem alone (h : Setup m i e) :
    load i e false false false=right seed e := by
  have d := h.rank.depth
  funext k
  rw [load]
  split
  · rfl
  rw [low h.phase (by omega)]
  simp

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
