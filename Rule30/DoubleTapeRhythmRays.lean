import Rule30.DoubleTapeRhythmPair
import Rule30.TransitFrontRegister

/-! Carry rays coexist with the stationary gate. A short odd
multiple of each dyadic delay puts the same four helper bits on
the same moving rays at two different physical positions. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Ruler
open Transit.Front (Rays)
set_option Elab.async false

def Returns (x : Row) (top : Int) :=
  ∀ n : Nat, ∀ i>top, Ruler.frame x (1111*n) i=x i

def gap (k m : Nat) := 101*2^k*(2*m+1)

theorem ticks (k m : Nat) : 11*gap k m=1111*2^k*(2*m+1) := by
  rw [gap,←Nat.mul_assoc,←Nat.mul_assoc]

private def multiplier (i : Nat) := (0x5ca9b84132070 >>> (4*i)) &&& 15

theorem aligned (k : Nat) : ∃ m≤12, gap k m%13=2 := by
  have live (i : Nat) : 101*2^i%13≠0 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ,←Nat.mul_assoc,←Nat.mod_mul_mod]
      omega
  have table (i : Fin 13) : i.val≠0 →
      multiplier i.val≤12 ∧ i.val*(2*multiplier i.val+1)%13=2 := by
    decide +revert +kernel
  obtain ⟨lt,h⟩ := table ⟨101*2^k%13,by omega⟩ (live k)
  exact ⟨_,lt,(Nat.mod_mul_mod ..).symm.trans h⟩

variable {x : Row} {a top : Int} {k m : Nat} {r : Nat → Int}

theorem Core.old (h : Core x a) {l : Nat} (e : l%13=2) :
    let b := a-11*l
    x b=true ∧ Helper x b ∧ x (b+9)=true ∧ x (b+10)=true ∧ x (b+11)=false := by
  have row (i : Nat) (hi : i≤11) : x (a-11*l+i)=Queue.Flare.bit (34+i) := by
    rw [h.1 _ (by omega)]
    exact Queue.Flare.same (by omega)
  have table (i : Fin 4) :
      Queue.Flare.bit (34+↑(5+i.val:Nat))=(9:Nat).testBit i.val := by
    decide +revert +kernel
  have first := row 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,Int.add_zero] at first
  refine ⟨first.trans (by decide),?_,
    (row 9 (by decide)).trans (by decide),(row 10 (by decide)).trans (by decide),
    (row 11 (by decide)).trans (by decide)⟩
  intro i hi
  rw [show a-11*l+5+i=a-11*l+↑(5+i:Nat) by omega,row _ (by omega)]
  exact table ⟨i,hi⟩

private theorem repeat_eq {t : Nat} (e : Ruler.frame x t=x) (n : Nat) : Ruler.frame x (t*n)=x := by
  induction n with
  | zero => rw [Nat.mul_zero,origin]
  | succ n ih => rw [Nat.mul_succ,add,ih,e]

theorem Core.rays (h : Core x a) (e : Returns x top) :
    ∃ r, Rays x 1111 r ∧ ∀ k, r k≤top := by
  have diff (k : Nat) : ∃ j, Rightmost (Ruler.frame x (1111*2^k)) x j ∧ j≤top := by
    obtain ⟨m,_,align⟩ := aligned k
    have ne : Ruler.frame x (1111*2^k)≠x := by
      intro eq
      have z := repeat_eq eq (2*m+1)
      rw [←ticks] at z
      have now : Ruler.frame x (11*gap k m) (a-11*gap k m)=false := by
        have f := (h.frame (gap k m)).2 0 (by decide)
        rw [Int.natCast_zero,Int.add_zero] at f
        exact f.trans (by decide)
      rw [z,(h.old align).1] at now
      contradiction
    obtain ⟨j,v⟩ := exists_rightmost ne (e (2^k))
    exact ⟨j,v,Int.le_of_not_gt (fun lt => v.1 (e (2^k) j lt))⟩
  exact ⟨fun k => Classical.choose (diff k),fun k => (Classical.choose_spec (diff k)).1,
    fun k => (Classical.choose_spec (diff k)).2⟩

theorem changed (g : Rays x 1111 r) (k m t : Nat) :
    Rightmost (Ruler.frame x (t+11*gap k m)) (Ruler.frame x t) (r k) := by
  rw [ticks]
  constructor
  · have f := g.right (k+1) t m (g.lower k)
    rw [Nat.pow_succ,←Nat.mul_assoc, Nat.mul_assoc _ 2 m] at f
    rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,g.flip,f]
    cases Ruler.frame x t (r k) <;> decide
  exact fun _ hi => g.right k t _ hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
