import Rule30.CookQueue

/-!
Pilot tapes of equal length, with opposite verdicts, whose launch
indices agree modulo any prescribed positive period. A run of 000
blocks occupies the same phases as a run of 001 blocks. Replacing a
block by 001 increases the launch index by a place-dependent amount.
-/

namespace Rule30.Cook.Clock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next)

def reports (w : Word) := Halts next Plan.pilot.marked (initial Plan.pilot.prog w)
def block (b : Bool) (w : Word) : Word := false :: false :: b :: w

def repeatBlocks (b : Bool) : Nat → Word → Word
  | 0,w => w
  | n+1,w => block b (repeatBlocks b n w)

def base : Word := []
def plain (n : Nat) : Word := repeatBlocks false n base
def mix (r n : Nat) : Word := repeatBlocks false r (repeatBlocks true n base)

theorem first (n : Nat) :
    (repeatBlocks true n base).head?=(plain n).head? := by
  cases n <;> rfl

theorem sameFirst (r n : Nat) : (mix r n).head?=(plain (r+n)).head? := by
  cases r with
  | zero => rw [Nat.zero_add];exact first n
  | succ r => rw [show r+1+n=r+n+1 by omega];rfl

theorem length (b : Bool) (n : Nat) (v : Word) :
    (repeatBlocks b n v).length=3*n+v.length := by
  induction n with
  | zero => simp [repeatBlocks]
  | succ n ih => simp only [repeatBlocks,block,List.length_cons,ih];omega

theorem sameSize (r n : Nat) : (mix r n).length=(plain (r+n)).length := by
  simp only [mix,plain,length];omega

theorem skip (r : Nat) (w : Word) : reports (repeatBlocks false r w) ↔ reports w := by
  induction r with
  | zero => rfl
  | succ r ih => exact (Ring.Window.pad _).trans ih

theorem off (n : Nat) : ¬reports (plain n) := by
  rw [plain,skip]
  exact Ring.miss

theorem on (r n : Nat) (positive : 0<n) : reports (mix r n) := by
  rw [mix,skip]
  cases n with
  | zero => contradiction
  | succ n => exact ⟨2,⟨rfl,rfl⟩⟩

/-- The bias can depend on the next bit or on reaching the end. -/
structure Radix (value : Word → Nat) where
  stride : Nat
  bias : Option Bool → Nat
  bump : Nat
  grows : 0<stride
  positive : 0<bump
  clock : ∀ (b : Bool) (w : Word),
    value (block b w)=stride*value w+bias w.head?+bump*b.toNat

def binary : Radix Queue.body where
  stride := 512
  bias := fun _ => 292
  bump := 128
  grows := by decide
  positive := by decide
  clock := by
    intro b w
    rw [block,Queue.body,Queue.body,Queue.body]
    cases b <;> simp [Bool.toNat] <;> omega

def hex : Radix Ring.body where
  stride := 4096
  bias := fun next => 204+256*Ring.digit false next
  bump := 416
  grows := by decide
  positive := by decide
  clock := by
    intro b w
    rw [block,Ring.body,Ring.body,Ring.body]
    cases b <;> simp [Ring.digit,Bool.toNat] <;> omega

namespace Radix
variable {value : Word → Nat} (c : Radix value)

def gap : Nat → Nat
  | 0 => 0
  | n+1 => c.stride*gap n+c.bump

theorem rises (n : Nat) : c.gap n<c.gap (n+1) := by
  induction n with
  | zero => simpa only [gap,Nat.mul_zero,Nat.zero_add] using c.positive
  | succ n ih =>
    have a := Nat.mul_lt_mul_of_pos_left ih c.grows
    exact Nat.add_lt_add_right a c.bump

theorem difference (n : Nat) :
    value (repeatBlocks true n base)=value (plain n)+c.gap n := by
  induction n with
  | zero => simp [repeatBlocks,plain,gap]
  | succ n ih =>
    rw [repeatBlocks,show plain (n+1)=block false (plain n) from rfl,
      c.clock,c.clock,first,
      ih,Nat.mul_add,gap]
    simp [Bool.toNat] <;> omega

theorem exchange (r n : Nat) :
    value (mix r n)+c.gap r=value (plain (r+n))+c.gap (r+n) := by
  induction r with
  | zero => simpa only [mix,repeatBlocks,gap,Nat.add_zero,Nat.zero_add] using c.difference n
  | succ r ih =>
    rw [show mix (r+1) n=block false (mix r n) from rfl,
      show r+1+n=r+n+1 by omega,show plain (r+n+1)=block false (plain (r+n)) from rfl,
      c.clock,c.clock,sameFirst,gap,gap]
    have g := congrArg (c.stride*·) ih
    simp only [Nat.mul_add] at g
    omega

theorem increases (r n : Nat) (h : 0<n) : c.gap r<c.gap (r+n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases z : n=0
    · subst n;exact c.rises r
    exact Nat.lt_trans (ih (by omega)) (c.rises _)

include c in
/-- A pair with the same tape length and the same phase on an
arbitrary m-tick clock. At most m blocks on each tape suffice. -/
theorem pair (m : Nat) (positive : 0<m) :
    ∃ (u v : Word) (k : Nat), ¬ reports u ∧ reports v ∧ u.length=v.length ∧
      v.length≤3*m ∧ 0<k ∧ value v=value u+m*k := by
  obtain ⟨r,s,lt,le,eq⟩ := Cascade.duplicate m (fun i => c.gap i%m)
    (fun _ => Nat.mod_lt _ positive)
  let n := s-r
  have e : r+n=s := by omega
  have a := c.exchange r n
  have b := c.increases r n (by omega)
  rw [e] at a b
  have z := Nat.mod_add_div (c.gap r) m
  have y := Nat.mod_add_div (c.gap s) m
  change c.gap r%m=c.gap s%m at eq
  refine ⟨plain s,mix r n,c.gap s/m-c.gap r/m,off _,on _ _ (by omega),?_,?_,?_,?_⟩
  · rw [sameSize,e]
  · rw [sameSize,e,plain,length,show base.length=0 from rfl]
    omega
  · have := Nat.lt_of_mul_lt_mul_left (show m*(c.gap r/m)<m*(c.gap s/m) by omega)
    omega
  rw [Nat.mul_sub]
  omega

end Radix
end Rule30.Cook.Clock
