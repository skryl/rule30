import Rule30.TwoSixValveRotorBlock

/-!
Self-delimiting binary predecessor fields. Width is recovered
by the first disagreement at offsets 1 and 2. A successful read
identifies both predecessor integers uniquely.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Packet (Has)

def page (n : Nat) : Int := -17*(n+1:Int)
def loc (n : Nat) := page (n+1)
def positive (n : Nat) := decide (0<n)
def width (x y : Nat) := (max x y).log2+1
def span (w : Nat) := 17*(w+2)

def field (x y : Nat) (i : Nat) :=
  block ((x-1).testBit i) ((y-1).testBit i)

structure Installed (u : Row) (x y w : Nat) : Prop where
  head : Held u (positive x) (positive y)
  bound : max x y<2^w
  guard : Has u (page 0) 17 (block false false)
  pair : ∀ i, i<w → Has u (loc i) 17 (field x y i)
  last : Has u (loc w) 17 term

structure Tape (u : Row) (a b w : Nat) : Prop where
  bound : a<2^w ∧ b<2^w
  data : ∀ i, i<w →
    u (loc i)=a.testBit i ∧ u (loc i+5)=b.testBit i ∧ u (loc i+1)=u (loc i+2)
  last : u (loc w+1)≠u (loc w+2)

variable {x y w t a b c d n : Nat} {u : Row}

theorem Installed.above (h : Installed u x y w) (l : n≤w) :
    ∃ f g, Has u (loc n+17) 17 (block f g) := by
  cases n with
  | zero => exact ⟨false,false,h.guard⟩
  | succ n =>
    rw [show loc (n+1)+17=loc n by unfold loc page;omega]
    exact ⟨_,_,h.pair n (by omega)⟩

theorem Installed.visible (h : Installed u x y w) (p : Checkpoint t) :
    Tape (frame u t) (x-1) (y-1) w := by
  have g := h.bound
  refine ⟨by omega,?_,?_⟩
  · intro i l
    obtain ⟨_,_,r⟩ := h.above (Nat.le_of_lt l)
    exact held (h.pair i l) r p
  obtain ⟨_,_,r⟩ := h.above (Nat.le_refl w)
  exact ends h.last r p

theorem Tape.unique (h : Tape u a b w) (k : Tape u c d n) :
    w=n ∧ a=c ∧ b=d := by
  have e : w=n := by
    by_cases i : w<n
    · exact False.elim (h.last (k.data _ i).2.2)
    by_cases j : n<w
    · exact False.elim (k.last (h.data _ j).2.2)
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

end Rule30.Two.Six.Valve.Rotor
