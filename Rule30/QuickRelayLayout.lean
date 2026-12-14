import Rule30.QuickRelay

/-!
Load a 32-bit word directly with v at site 2, or start eight ticks
earlier at a selected instruction which writes this latch by itself.
The same physical detector encodes every returned value.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay
open Return (Safe start half)

def input (v : Bool) (tail : Nat) := start (seed v ||| (tail <<< 757))
def prepare (tail : Nat) := start (0x8065de ||| (tail <<< 765))

theorem withTail (x tail n : Nat) : Prefix (start (x ||| (tail <<< n))) x n := by
  refine ⟨_,rfl,?_⟩
  intro i hi
  rw [start,start,state,state]
  split
  · rfl
  exact Agree.of_or x tail n _ (by omega)

theorem loaded (v : Bool) (tail : Nat) : Loaded (input v tail) v := withTail _ _ _

theorem layout (v : Bool) (tail : Nat) (i : Int) :
    input v tail i=
      if i≤0 then wall 4 (-i).toNat else if i=2 then v
      else if i≤32 then (0x83d162f5:Nat).testBit (i-1).toNat
      else if i≤757 then false else tail.testBit (i-758).toNat := by
  rw [input,start,state]
  split
  · rfl
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,seed,set_bit]
  have small (e : 32<i) : (0x83d162f5:Nat).testBit (i-1).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x83d162f5<2^32 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases p : i≤757
  · rw [decide_eq_false (by omega : ¬757≤(i-1).toNat),Bool.false_and,Bool.or_false]
    by_cases u : i=2
    · rw [u,if_pos (by decide),if_pos rfl]
    rw [if_neg (by omega),if_neg u]
    split
    · rfl
    exact small (by omega)
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg p,
    small (by omega),Bool.false_or,decide_eq_true (by omega : 757≤(i-1).toNat),Bool.true_and,
    show (i-1).toNat-757=(i-758).toNat by omega]

theorem voyage (v : Bool) (tail : Nat) :
    run (input v tail) 168 55=v ∧ run (input v tail) 248 47=v ∧
    First (input v tail) (if v then 485 else 533) v := by
  have h := loaded v tail
  rw [show (if v then 485 else 533)=date v v v by cases v <;>rfl]
  exact ⟨Loaded.send h,Loaded.storage h,Loaded.ordinary h⟩

private theorem certified : Safe 0x8065de ∧ test 0x8065de 5 true=true ∧
    ∀ v : Bool, set (half 0x8065de 8) 1 v=seed v := by decide +kernel

theorem first (tail : Nat) : First (prepare tail) 5 true :=
  (withTail _ tail 765).hit (by decide) certified.1 certified.2.1

theorem write (tail : Nat) (v : Bool) : Loaded (edit (prepare tail) 5 v) v := by
  have h := (withTail _ tail 765).change certified.1 (by decide) 1
    (by decide : 8≤765) (by decide) v
  rw [certified.2.2 v] at h
  exact h

theorem issued (tail : Nat) : Loaded (run (prepare tail) 8) true := by
  have h := write tail true
  change Loaded (putAt (run (prepare tail) 8) 2 true) true at h
  have e := putAt_same (run (prepare tail) 8) 2
  rw [(show run (prepare tail) 8 2=true from (first tail).latch)] at e
  rwa [e] at h

theorem second (tail : Nat) : First (run (prepare tail) 8) 485 true :=
  Loaded.ordinary (issued tail)

end Rule30.Quick.Dispatch.Feed.Relay
