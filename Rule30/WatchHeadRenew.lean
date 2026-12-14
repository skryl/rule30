import Rule30.WatchHeadCascadeRepeat

/-!
A compact port for two unbounded balances. Every eight ticks it
toggles one parity bit and carries the other forward. The same two
raw rays serve at every visit. The constant one below them sends
their NOR on the first tick, including after either site is changed.
-/
namespace Rule30.HeadRenew
open HeadCompare (Fields replace)
open HeadCascade (nor)
open Packet (Has evolve)

def word (x y q : Bool) := 0x211+2*x.toNat+4*y.toNat+8*q.toNat

def Port (v : Row) (j : Int) (x y q : Bool) :=
  ∀ i : Nat, (word x y q).testBit i=v (j+i)

variable {v : Row} {j : Int} {x y q : Bool}

theorem Port.read (h : Port v j x y q) :
    Fields v j x y true ∧ v (j+3)=q := by
  have t : ∀ x y q : Bool, (word x y q).testBit 1=x ∧
      (word x y q).testBit 2=y ∧ (word x y q).testBit 0=true ∧
      (word x y q).testBit 3=q := by decide +kernel
  obtain ⟨a,b,c,d⟩ := t x y q
  have p := h 0
  rw [Int.natCast_zero,Int.add_zero] at p
  exact ⟨⟨(h 1).symm.trans a,(h 2).symm.trans b,p.symm.trans c⟩,(h 3).symm.trans d⟩

theorem short (x y q : Bool) {i : Nat} (h : 10≤i) : (word x y q).testBit i=false := by
  have b : ∀ x y q : Bool, word x y q<2^10 := by decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (b x y q)
    (Nat.pow_le_pow_right (by decide) h))

theorem Port.top (h : Port v j x y q) :
    v (j+9)=true ∧ ∀ i>j+9, v i=false := by
  have b : ∀ x y q : Bool, (word x y q).testBit 9=true := by decide +kernel
  refine ⟨(h 9).symm.trans (b x y q),?_⟩
  intro i hi
  have g := h (i-j).toNat
  rw [short _ _ _ (by omega),show j+↑(i-j).toNat=i by omega] at g
  exact g.symm

theorem Port.advance (h : Port v j x y q) :
    Port (run v 8) (j+8) (x ^^ !q) (y ^^ q) (!q) := by
  have t : ∀ x y q : Bool,
      evolve (word x y q) 8=word (x ^^ !q) (y ^^ q) (!q) := by decide +kernel
  intro i
  have w : Has v j (i+1+2*8) (word x y q) := fun k _ => h k
  rw [←t]
  exact w.after 8 (m:=i+1) (Nat.le_refl _) i (by omega)

theorem Port.emit (h : Port v j x y q) : step v (j+1)=nor x y := by
  rw [step,Int.add_sub_cancel,h.read.1.2.2,h.read.1.1,show j+1+1=j+2 by omega,
    h.read.1.2.1]
  cases x <;> cases y <;> rfl

theorem Port.choice (h : Port v j x y q) (p : Bool) :
    Port (HeadSplit.put v (j+3) p) j x y p := by
  have b : ∀ x y q p : Bool, ∀ i : Fin 10, (word x y p).testBit i.val =
      if i.val=3 then p else (word x y q).testBit i.val := by decide +kernel
  intro i
  rw [HeadSplit.put,←h]
  simp only [show j+↑i=j+3 ↔ i=3 by omega]
  by_cases a : i<10
  · exact b x y q p ⟨i,a⟩
  rw [short _ _ _ (by omega),short _ _ _ (by omega),if_neg (by omega)]

theorem Port.store (h : Port v j x y q) (a b : Bool) :
    Port (replace v j a b) j a b q := by
  have t : ∀ x y q a b : Bool, ∀ i : Fin 10, (word a b q).testBit i.val =
      if i.val=1 then a else if i.val=2 then b else (word x y q).testBit i.val := by
    decide +kernel
  intro i
  rw [replace,←h]
  simp only [show j+↑i=j+1 ↔ i=1 by omega,show j+↑i=j+2 ↔ i=2 by omega]
  by_cases u : i<10
  · exact t x y q a b ⟨i,u⟩
  rw [short _ _ _ (by omega),short _ _ _ (by omega),if_neg (by omega),if_neg (by omega)]

theorem Port.shield (h : Port v j x y q) (a b : Bool) (i : Int) (l : i<j+1) :
    step (replace v j a b) i=step v i := by
  have lo (k : Int) (p : k≤j) : replace v j a b k=v k := by
    rw [replace,if_neg (by omega),if_neg (by omega)]
  rw [step,step,lo (i-1) (by omega),lo i (by omega)]
  by_cases p : i=j
  · simp [p,h.read.1.2.2,localRule]
  rw [lo _ (by omega)]

end Rule30.HeadRenew
