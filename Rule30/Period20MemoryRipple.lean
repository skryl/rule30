import Rule30.Period20MemoryPayload

/-! The long layout uses the changing target to update the next cell to its west. The two cells decrement a two-bit number on every enabled visit with a high control cell. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def ripple (go y z : Bool) := z ^^ (go && !y)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 128000000 in
theorem rippleTable : ∀b go y z : Bool,
    westStep true b go y 1 z.toNat=(ripple go y z).toNat := by decide +kernel

variable {x : Row} {b go : Bool}

theorem oneCell (x : Row) : Payload x 1 (x 17).toNat := by
  intro i h
  change i<1 at h
  have e : i=0 := by omega
  subst i
  change x 17=(x 17).toNat.testBit 0
  cases x 17 <;> decide

theorem Loaded.rippleStep (h : Loaded x b go true.toNat) :
    frame x (spacing true) 17=ripple go (x 18) (x 17) := by
  have u := h.write (oneCell x)
  rw [rippleTable] at u
  have a := u 0 (by decide : 0<1)
  change frame x (spacing true) 17=(ripple go (x 18) (x 17)).toNat.testBit 0 at a
  rw [a]
  cases ripple go (x 18) (x 17) <;> decide

/-- The low bit is the first target of the stored control. -/
def count (x : Row) := 2*(x 17).toNat+(x 18).toNat

theorem decBits : ∀y z : Bool,
    2*(ripple true y z).toNat+(target true false true y).toNat=
      (2*z.toNat+y.toNat+3)%4 := by decide

theorem Loaded.decrement (h : Loaded x false true true.toNat) :
    count (frame x (spacing true))=(count x+3)%4 := by
  rw [count,h.rippleStep,h.back.2]
  exact decBits (x 18) (x 17)

theorem Loaded.down (h : Loaded x false true true.toNat) (n : Nat) :
    count (frame x (visit true n))=(count x+3*n)%4 := by
  induction n with
  | zero =>
    have e : count x<4 := by
      unfold count
      cases x 17 <;> cases x 18 <;> decide
    simp [visit,Ruler.origin,Nat.mod_eq_of_lt e]
  | succ n ih =>
    have e := (h.visits n).1
    rw [show storeAt true false true n=false by unfold storeAt;split <;> rfl] at e
    rw [visit,Nat.succ_mul,←visit,Ruler.add,e.decrement,ih,Nat.mod_add_mod]
    congr 1

end Rule30.Period20.Memory
