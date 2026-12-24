import Rule30.Period20MemoryWord

/-! A 40-tick moving-frame cycle between fixed alternating and period-five exteriors. The eastern input repeats after twenty ticks, while the western pair has only two phases. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def west (t : Nat) (j : Int) := decide ((j-↑t)%2=0)

def east (t : Nat) (j : Int) :=
  let d := (j-27-2*↑t)%5
  decide (1≤d ∧ d≤3)

/-- Sites −204 through 28 in increasing order from the low bit.
The rightmost two bits come from the period-five exterior. -/
def slab : Nat → Nat
  | 0 => 0x146bf8295e1c4b914f1c2cf8abea5c6a58cffaff9ec41421ca99e457f55
  | n+1 => nextWord (slab n)%2^231+((east (n+1) 27).toNat+2*(east (n+1) 28).toNat)*2^231

def word (t : Nat) := slab (t%40)
def row (t : Nat) : Row := fun j =>
  if j< -204 then west t j else if 27≤j then east t j else (word t).testBit (j+204).toNat

set_option maxHeartbeats 24000000 in
theorem cycle : ∀t : Fin 40,
    word (t.val+1)%2^231=nextWord (word t.val)%2^231 ∧
    (word t.val).testBit 231=east t.val 27 ∧ (word t.val).testBit 232=east t.val 28 ∧
    (word t.val)%8=(if t.val%2=0 then 5 else 2) := by decide +kernel

variable (t : Nat) (j : Int)

theorem sides :
    word (t+1)%2^231=nextWord (word t)%2^231 ∧
    (word t).testBit 231=east t 27 ∧ (word t).testBit 232=east t 28 ∧
    (word t)%8=(if t%2=0 then 5 else 2) := by
  have h := cycle ⟨t%40,by omega⟩
  dsimp only [word,east] at h ⊢
  rw [Nat.mod_mod, Nat.mod_add_mod, show (t%40)%2=t%2 by omega,
    show (27-27-2*↑(t%40):Int)%5=(27-27-2*↑t)%5 by omega,
    show (28-27-2*↑(t%40):Int)%5=(28-27-2*↑t)%5 by omega] at h
  exact h

theorem low (l : j≤ -202) : row t j=west t j := by
  rw [row]
  split
  · rfl
  next a =>
    rw [if_neg (by omega : ¬27≤j)]
    have h := (sides t).2.2.2
    have b : ∀i<3,(word t).testBit i= (if t%2=0 then 5 else 2 : Nat).testBit i := by
      intro i hi
      rw [←h,show 8=2^3 by rfl,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    rw [b _ (by omega),west]
    have w : j= -204 ∨ j= -203 ∨ j= -202 := by omega
    split <;> rcases w with rfl|rfl|rfl <;>
      first | rw [decide_eq_true (by omega)] ; rfl | rw [decide_eq_false (by omega)] ; rfl

theorem high (l : 27≤j) : row t j=east t j := by
  rw [row,if_neg (by omega : ¬j< -204),if_pos l]

theorem interval (a : -204≤j) (b : j≤28) : row t j=(word t).testBit (j+204).toNat := by
  rw [row,if_neg (by omega : ¬j< -204)]
  split
  next h =>
    rcases (show j=27 ∨ j=28 by omega) with rfl|rfl
    · exact (sides t).2.1.symm
    · exact (sides t).2.2.1.symm
  rfl

private theorem xorOr {a b c d : Bool} (h : a=true ↔ ¬(b=true ↔ c=true ∨ d=true)) :
    a=(b ^^ (c || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem advance :
    row (t+1) j=(row t j ^^ (row t (j+1) || row t (j+2))) := by
  by_cases a : j< -204
  · rw [low _ _ (by omega),low _ _ (by omega),low _ _ (by omega),low _ _ (by omega)]
    apply xorOr
    simp only [west,decide_eq_true_eq]
    omega
  by_cases b : 27≤j
  · rw [high _ _ b,high _ _ b,high _ _ (by omega),high _ _ (by omega)]
    apply xorOr
    simp only [east,decide_eq_true_eq]
    omega
  have g := congrArg (fun w : Nat => w.testBit (j+204).toNat) (sides t).1
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
    Bool.true_and,Bool.true_and,bitStep] at g
  rw [interval _ _ (by omega) (by omega),interval _ _ (by omega) (by omega),
    interval _ _ (by omega) (by omega),interval _ _ (by omega) (by omega),
    show (j+1+204).toNat=(j+204).toNat+1 by omega,show (j+2+204).toNat=(j+204).toNat+2 by omega]
  exact g

theorem quiet (p : Nat) : frame (row p) t=row (p+t) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero]
  | succ t ih =>
    funext j
    rw [evolve,ih,←Nat.add_assoc,advance]

theorem returns (p : Nat) (g : t%40=p%40) : row t=row p := by
  funext j
  simp only [row,word,west,east,g,show (j-↑t)%2=(j-↑p)%2 by omega,
    show (j-27-2*↑t)%5=(j-27-2*↑p)%5 by omega]

end Rule30.Period20.Memory
