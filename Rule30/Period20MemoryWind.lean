import Rule30.Period20MemoryPins

/-! Exact recurrence on the finite patch east of and including site 18. Only the two bits from the unchanged periodic exterior enter the step. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

/-- A two-bit boundary read directly from the period-five half-line. -/
def supply (t : Nat) := (east t 30).toNat + 2*(east t 31).toNat

def width (k : Nat) := 12+20*k

def extend (n t w : Nat) := 2^n*supply t + w%2^n

def sweep (n w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => nextWord (extend n t (sweep n w t))%2^n

def Fits (x : Row) (k w : Nat) := Block.atSite ⟨width k,w⟩ x 18
def Wind (x : Row) (k : Nat) (t : Nat) := ∀j>pos k,x j=east t j

variable {x : Row} {b go : Bool} {k t w : Nat}

theorem Loaded.wind (h : Loaded x b go k) (u : Nat) : Wind (frame x u) k u := by
  have a : ∀j≥pos k+1,x j=row 0 j := by
    intro j g
    rw [h j (by unfold pos at g;omega),(installation b go k j).2 (by omega),
      high _ j (by unfold pos at g;omega)]
  intro j g
  rw [Ruler.same a u j (by omega),quiet,Nat.zero_add,high _ _ (by unfold pos at g;omega)]

theorem feed (i : Nat) (l : i<2) :
    east t (18+↑(width k+i:Nat))=(supply t).testBit i := by
  have r : ∀a b : Bool,(a.toNat+2*b.toNat).testBit 0=a ∧
      (a.toNat+2*b.toNat).testBit 1=b := by decide
  have e := r (east t 30) (east t 31)
  unfold supply east width
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [show (18+↑(12+20*k+0:Nat)-27-2*↑t:Int)%5=(30-27-2*↑t)%5 by omega]
    exact e.1.symm
  rw [show (18+↑(12+20*k+1:Nat)-27-2*↑t:Int)%5=(31-27-2*↑t)%5 by omega]
  exact e.2.symm

theorem Fits.extend (h : Fits x k w) (g : Wind x k t) :
    Block.atSite ⟨width k+2,Memory.extend (width k) t w⟩ x 18 := by
  intro i hi
  change i<width k+2 at hi
  dsimp only [Memory.extend]
  rw [Nat.testBit_two_pow_mul_add (supply t) (Nat.mod_lt w (Nat.pow_pos (by decide)))]
  split
  next l =>
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact h i l
  next l =>
    rw [g _ (by unfold pos;unfold width at *;omega)]
    have a : i-width k<2 := by omega
    have e := feed (k:=k) (t:=t) _ a
    rwa [show width k+(i-width k)=i by omega] at e

theorem Fits.next (h : Fits x k w) (g : Wind x k t) :
    Fits (frame x 1) k (nextWord (Memory.extend (width k) t w)%2^width k) := by
  intro i hi
  change i<width k at hi
  have q := h.extend g
  dsimp only
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,bitStep,evolve x 0,
    Ruler.origin,q i (show i<width k+2 by omega),
    show 18+↑i+1=(18:Int)+↑(i+1:Nat) by omega,q (i+1) (show i+1<width k+2 by omega),
    show 18+↑i+2=(18:Int)+↑(i+2:Nat) by omega,q (i+2) (show i+2<width k+2 by omega)]

theorem Loaded.sweep (h : Loaded x b go k) (q : Fits x k w) (u : Nat) :
    Fits (frame x u) k (Memory.sweep (width k) w u) := by
  induction u with
  | zero => rw [Ruler.origin];exact q
  | succ u ih =>
    rw [Ruler.add,Memory.sweep]
    exact ih.next (h.wind u)

end Rule30.Period20.Memory
