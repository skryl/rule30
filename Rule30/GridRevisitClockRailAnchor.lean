import Rule30.GridRevisitClockRail
import Rule30.Plan.Packed

/-!
A short word identifies one phase and one position in the 15 by
713 idle field. The check uses one bit lane per position. A report
also requires an additional low where that phase must be high.
-/
namespace Rule30.Grid.Revisit.ClockRail
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
open Plan.Packed (ones ones_bit)
set_option exponentiation.threshold 1600

def twice (t : Nat) := slab t%2^713 ||| (slab t <<< 713)

def misses (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => misses t k ||| ((twice t >>> k) ^^^
      (if minusBits.testBit (536+k) then ones 713 else 0))

def hits (t : Nat) := ((ones 713 ^^^ misses t 20) &&& ones 713)

theorem index : ∀t : Fin 15, hits t.val=(if t.val=0 then 2^536 else 0) := by
  decide +kernel

theorem phase (t : Nat) : slab (t%15)=slab t := by simp [slab,part]

theorem twice_read (t r : Nat) (l : r<1426) :
    (twice t).testBit r=(slab t).testBit (r%713) := by
  rw [twice,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases a : r<713
  · rw [Nat.mod_eq_of_lt a,decide_eq_true a,decide_eq_false (by omega : ¬r≥713)]
    simp
  rw [show r%713=r-713 by omega,decide_eq_false a,decide_eq_true (by omega : r≥713)]
  simp

theorem anchor {t r : Nat} (l : r<713)
    (h : ∀k,k<20 → (slab t).testBit ((r+k)%713)=minusBits.testBit (536+k)) :
    t%15=0 ∧ r=536 := by
  have a (k : Nat) (p : k≤20) : (misses (t%15) k).testBit r=false := by
    induction k with
    | zero => simp [misses]
    | succ k ih =>
      rw [misses,Nat.testBit_or,ih (by omega),Bool.false_or,Nat.testBit_xor,
        Nat.testBit_shiftRight,Nat.add_comm k r,twice_read _ _ (by omega),phase,h k (by omega)]
      cases minusBits.testBit (536+k) <;> simp [l]
  have z := congrArg (fun b : Nat=>b.testBit r) (index ⟨t%15,by omega⟩)
  dsimp only [hits] at z
  rw [Nat.testBit_and,Nat.testBit_xor,a _ (by decide),ones_bit,decide_eq_true l] at z
  split at z
  · rename_i p
    rw [Nat.testBit_two_pow] at z
    exact ⟨p, (of_decide_eq_true z.symm).symm⟩
  simp at z

def face : Nat → Bool
  | 0 => false
  | k+1 => minusBits.testBit k

def Mark (x : Tape) (r : Nat) := ∀u,u<557 → x (r+u)=face u

theorem miss {t r : Nat} (h : ∀u,u<557 → (slab t).testBit ((r+u)%713)=face u) :
    False := by
  have a := anchor (t:=t) (r:=(r+537)%713) (by omega) (by
    intro k l
    rw [show ((r+537)%713+k)%713=(r+(536+k+1))%713 by omega,h _ (by omega),face])
  have p := h 0 (by decide)
  rw [show (r+0)%713=712 by omega,←phase,a.1] at p
  exact (by decide : (slab 0).testBit 712≠face 0) p

end Rule30.Grid.Revisit.ClockRail
