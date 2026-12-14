import Rule30.CompassPrefix

/-!
A command changes at most two bits of the measured word. Both
bits enter the real trajectory before the counter is materialized.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler
open Motion (Tape)

set_option exponentiation.threshold 3000

namespace Command

def value (o : Command) (s : Nat) := o.result (bitAt s)

def tag (o : Command) (s : Nat) :=
  Archive.tagged s (o.value s) ^^^ (o.replace.toNat <<< 1978)

def next (o : Command) (s : Nat) := evolve (o.tag s) 1681

theorem tag_bit (o : Command) (s i : Nat) :
    (o.tag s).testBit i=
      if i=1977 then o.value s else
        (evolve (prepend s) 953).testBit i ^^ (o.replace && decide (i=1978)) := by
  rw [tag,Nat.testBit_xor,Archive.tagged_bit]
  have aux (b : Bool) : (b.toNat <<< 1978).testBit i=(b && decide (i=1978)) := by
    cases b
    · simp
    rw [Bool.toNat_true,Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp [eq_comm]
  rw [aux]
  split
  · subst i; simp
  rfl

theorem sample_eq (s : Nat) : (Command.mk false false).next s=Wake.next s := by
  have r : (Command.mk false false).value s=bitAt s := by simp [value,result]
  rw [next,tag,r]
  change evolve (Archive.tagged s (bitAt s) ^^^ ((0:Nat) <<< 1978)) 1681=_
  simp only [Nat.zero_shiftLeft,Nat.xor_zero]
  exact Archive.actual s

theorem flip_eq (s : Nat) : (Command.mk false true).next s=Wake.change s := by
  have r : (Command.mk false true).value s=(!bitAt s) := by simp [value,result]
  rw [next,tag,r]
  change evolve (Archive.tagged s (!bitAt s) ^^^ ((0:Nat) <<< 1978)) 1681=_
  simp only [Nat.zero_shiftLeft,Nat.xor_zero]
  rw [Archive.tagged]
  have e : bitAt s≠(!bitAt s) := by cases bitAt s <;> decide
  simp only [bitAt] at e ⊢
  rw [if_neg e]
  rfl

end Command

variable {o : Command} {w : Tape} {x : Row} {s : Nat}

theorem twin_pack (p : Packed x 0 s) : Packed (twin x) 0 s := by
  intro i
  rw [twin,if_neg (by omega),p]

theorem Active.sampled (h : Active o w x) (p : Packed x 0 s) :
    Wake.signal x=bitAt s := by
  rw [h.signal,← (receive h.fresh.tape).2]
  exact physical h.fresh (twin_pack p)

theorem Active.saved (h : Active o w x) (p : Packed x 0 s) :
    run x 953 296=o.value s := by rw [h.table.2.2.2,h.sampled p,Command.value]

theorem Active.tag (h : Active o (contact false w) x) (p : Packed x 0 s) :
    Packed (run x 953) (-1681) (o.tag s) := by
  intro i
  have q : Packed (run (twin x) 953) (-1681) (evolve (prepend s) 953) :=
    packed_step (h.fresh.prepend (twin_pack p)) 953
  rw [Command.tag_bit]
  by_cases e : i=1977
  · rw [if_pos e,e]
    exact h.saved p
  rw [if_neg e,← q]
  by_cases eq : i=1978
  · rw [eq,decide_eq_true rfl,Bool.and_true]
    exact h.high 953
  rw [decide_eq_false eq,Bool.and_false,Bool.xor_false]
  by_cases lo : i<1977
  · rw [show (-1681:Int)+i=295-↑(1976-i:Nat) by omega,h.left,h.fresh.first]
    exact stable _ _ _ (by omega)
  have m := Ruler.same (a:= -655) h.same 953 (-1681+i-953) (by omega)
  rwa [frame,frame,show (-1681:Int)+i-953+↑(953:Nat)= -1681+i by omega] at m

theorem Active.next (h : Active o (contact false w) x) (p : Packed x 0 s) :
    Packed (run x 2634) 0 (o.next s) := by
  rw [show 2634=953+1681 by decide,run_add]
  exact packed_step (h.tag p) 1681

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
