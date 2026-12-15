import Rule30.TwoSixValveJointInput

/-!
At all four checkpoints the two high digits are read at
offsets 0 and 6. The first block with both markers low
at offsets 9 and 12 is the end.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Ruler (frame)
open Packet (Has evolve)
open Plan.Packed (join)

def tick (p : Nat) := if p=0 then 0 else p+4

def present (u : Row) (i : Nat) := u (address i+9) || u (address i+12)

structure Tape (u : Row) (a b w : Nat) : Prop where
  bound : a<2^w ∧ b<2^w
  data : ∀ i, i<w → u (address i)=a.testBit i ∧
    u (address i+6)=b.testBit i ∧ present u i=true
  last : present u w=false

def Pair (v : Nat) (x y : Bool) :=
  v.testBit 0=x ∧ v.testBit 6=y ∧ (v.testBit 9 || v.testBit 12)=true

instance (v : Nat) (x y : Bool) : Decidable (Pair v x y) := by unfold Pair;infer_instance

private theorem live (x y a b : Bool) (p : Nat) (g : Checkpoint p) :
    Pair (evolve (join 1 19 (block x y) (block a b)) (tick p)) x y ∧
    Pair (evolve (join 1 19 (block x y) 0) (tick p)) x y := by
  rcases g with rfl|rfl|rfl|rfl <;> decide +revert +kernel

theorem editable (x y : Bool) (i : Fin 19) :
    (block x y).testBit i.val=
      if i.val=0 then x else if i.val=6 then y else (block false false).testBit i.val :=
  by decide +revert +kernel

variable {x y w p a b c d n : Nat} {u : Row}

theorem Ready.slice (h : Ready u x y w) (g : Checkpoint p) (i : Nat) :
    Has (frame u (tick p)) (address i) 13
      (evolve (join 1 19 (word x y w i) (word x y w (i+1))) (tick p)) := by
  have e : Has u (address i+↑(19:Nat)) 19 (word x y w (i+1)) := by
    rw [show address i+↑(19:Nat)=address (i+1) by unfold address;omega]
    exact h.store _
  have k : tick p≤12 := by unfold tick;unfold Checkpoint at g;split <;> omega
  have r := ((h.store i).append e).after (m:=13) (tick p) (by omega)
  intro j l
  rw [r j l,frame];congr 1;omega

theorem Ready.visible (h : Ready u x y w) (g : Checkpoint p) :
    Tape (frame u (tick p)) (x-1) (y-1) w := by
  have b := h.bound
  refine ⟨by omega,?_,?_⟩
  · intro i l
    have t : Pair (evolve (join 1 19 (word x y w i) (word x y w (i+1))) (tick p))
        ((x-1).testBit i) ((y-1).testBit i) := by
      have v := live ((x-1).testBit i) ((y-1).testBit i)
        ((x-1).testBit (i+1)) ((y-1).testBit (i+1)) p g
      rw [word,if_pos l,word]
      split
      · exact v.1
      exact v.2
    have r := h.slice g i
    unfold Pair at t
    rw [r 0 (by decide),r 6 (by decide),r 9 (by decide),r 12 (by decide)] at t
    simpa only [present,Int.natCast_zero,Int.add_zero] using t
  have r := h.slice g w
  rw [word,if_neg (by omega),word,if_neg (by omega)] at r
  have a : evolve (join 1 19 0 0) (tick p)=0 := by
    rcases g with rfl|rfl|rfl|rfl <;> decide
  rw [a] at r
  have f := r 9 (by decide)
  have q := r 12 (by decide)
  change (frame u (tick p) (address w+↑(9:Nat)) || frame u (tick p) (address w+↑(12:Nat)))=false
  rw [←f,←q];rfl

theorem Tape.unique (h : Tape u a b w) (k : Tape u c d n) :
    w=n ∧ a=c ∧ b=d := by
  have e : w=n := by
    by_cases i : w<n
    · exact False.elim (Bool.noConfusion (h.last.symm.trans (k.data _ i).2.2))
    by_cases j : n<w
    · exact False.elim (Bool.noConfusion (k.last.symm.trans (h.data _ j).2.2))
    omega
  subst n
  refine ⟨rfl,?_,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<w
    · exact (h.data _ l).1.symm.trans (k.data _ l).1
    have g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.bound.1 g),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k.bound.1 g)]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<w
  · exact (h.data _ l).2.1.symm.trans (k.data _ l).2.1
  have g := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.bound.2 g),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k.bound.2 g)]

end Rule30.Two.Six.Valve.Rotor.Joint
