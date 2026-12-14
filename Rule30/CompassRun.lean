import Rule30.CompassSupply

/-!
A single Rule 30 orbit performs an arbitrary succession of holds
and switches. Its left half depends only on the program.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

def payload (s : Form) :=
  if s=.left then s.word ||| (2 <<< 25) else s.word

def seed (p : Program) (c : Nat) : Row := fun j =>
  if j<0 then material p 0 (-1-j).toNat
  else if j<gap c then stock 0 j
  else (payload (form c)).testBit (j-gap c).toNat

def count (p : Program) (c : Nat) : Nat → Nat
  | 0 => c
  | n+1 => update (p n) (count p c n)

def checkpoint (x : Row) (n : Nat) :=
  shift (frame x (820*n)) (-940*n)

def base (n : Nat) : Int := -120*n

variable {p q : Program} {i c n : Nat} {x : Row}

theorem seed.left (p : Program) (a b : Nat) (j : Int) (lo : j<0) :
    seed p a j=seed p b j := by rw [seed,seed,if_pos lo,if_pos lo]

theorem seed.right (p : Program) (c : Nat) (j : Int) (lo : gap c+31≤j) :
    seed p c j=false := by
  have b := gap_nonneg c
  rw [seed,if_neg (by omega),if_neg (by omega)]
  have small (s : Form) (e : s≠.bare) : payload s<2^31 := by
    cases s <;> first | decide | contradiction
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (small _ (by unfold form; split <;> decide))
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem install (s : Form) (a : Int)
    (e : ∀ j : Nat, x (a+j)=(payload s).testBit j) : Head s x a := by
  have h (s : Form) :
      LowEq (payload s) s.word s.span ∧
      0<s.group.count ∧
      LowEq (payload s >>> s.span) (s.group.word 0) s.group.width := by
    cases s <;> decide +kernel
  refine ⟨fun i hi => (e i).trans ((h s).1.read _ hi),
    ⟨0,(h s).2.1,fun i hi => ?_⟩⟩
  rw [show a+↑s.span+i=a+↑(s.span+i:Nat) by omega,e,
    ← (h s).2.2.read _ hi,Nat.testBit_shiftRight]

theorem initial (p : Program) (c : Nat) : Active p 0 c (seed p c) := by
  have b := gap_nonneg c
  refine ⟨⟨fun j lo hi => ?_,install _ _ (fun j => ?_)⟩,fun d => ?_⟩
  · rw [seed,if_neg (by omega),if_pos hi]
  · rw [seed,if_neg (by omega),if_neg (by omega),
        show (gap c+j-gap c).toNat=j by omega]
  · rw [seed,if_pos (by omega),show (-1-(-1-(d:Int))).toNat=d by omega]

theorem checkpoint.next (x : Row) (n : Nat) :
    checkpoint x (n+1)=advance (checkpoint x n) := by
  rw [advance,checkpoint,checkpoint,move,← add,Nat.mul_succ]
  funext j
  rw [shift,shift,shift]
  congr 1
  omega

theorem Active.orbit (h : Active p 0 c x) (n : Nat) :
    Active p n (count p c n) (checkpoint x n) := by
  induction n with
  | zero =>
    rw [show checkpoint x 0=x by funext j;simp [checkpoint,origin,shift],count]
    exact h
  | succ n ih => rw [checkpoint.next,count];exact ih.next

theorem ready (p : Program) (c n : Nat) :
    Active p n (count p c n) (checkpoint (seed p c) n) :=
  (initial p c).orbit n

theorem clock (x : Row) (n : Nat) (j : Int) :
    checkpoint x n j=run x (820*n) (base n+j) := by
  rw [checkpoint,shift,frame]
  unfold base
  congr 1
  omega

theorem orbit (p : Program) (c n : Nat) :
    let x := seed p c
    let k := count p c n
    let b := base n
    let t := 820*n
    run x t (b-1)=!(p n) ∧ run x t (b+3)=decide (k=0) ∧
    (∀ j, 0≤j → j<gap k → run x t (b+j)=stock 0 j) ∧
    (k≠0 → run x t (b+202*k-2)=false ∧ stock 0 (202*k-2)=true) := by
  have a := ready p c n
  dsimp only
  have r := a.command
  have z := a.1.zero
  rw [clock,show base n+ -1=base n-1 by omega] at r
  rw [clock] at z
  refine ⟨r,z,fun j lo hi => ?_,fun ne => ?_⟩
  · rw [← clock,a.1.1 j lo hi]
  have u := a.1.positive ne
  rw [clock,show base n+(202*↑(count p c n)-2)=base n+202*↑(count p c n)-2 by omega] at u
  exact u

theorem feedback (p : Program) (c n : Nat) :
    let x := seed p c
    let b := base n
    let t := 820*n
    run x (t+820) (b-117)=
      (run x t (b+3) ^^ !run x t (b-1)) := by
  dsimp only
  have u := (orbit p c (n+1)).2.1
  rw [Nat.mul_succ,show base (n+1)+3=base n-117 by unfold base;omega] at u
  rw [u,(orbit p c n).1,(orbit p c n).2.1,count,update]
  by_cases e : count p c n=0 <;> cases d : p n <;> simp [e]

end Rule30.Rotor.Front.Pair.Compass
