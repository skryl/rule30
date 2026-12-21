import Rule30.LampStopCarrier29RimStation

/-! An untimed physical alignment mark. Fourteen bits suffice to distinguish a single
offset in one complete period of the untouched western field. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def mark : Nat := 0x2edb

def pair (p : Nat) :=
  ((Plate.cell.word p)%2^293) ||| ((Plate.cell.word (p+9)) <<< 293)

/-- Each bit tests one possible offset. The first tested offset is one. -/
private def scan (x : Nat) : Nat → Nat
  | 0 => 2^293-1
  | k+1 => scan x k &&& ((x >>> (1+k)) ^^^ (if mark.testBit k then 0 else 2^293-1))

private theorem verified : ∀p : Fin 58,
    scan (pair p.val) 14=(if p.val=0 then 2^292 else 0) := by decide +kernel

private theorem relevant (x k i : Nat) (l : i<293) :
    (scan x k).testBit i=true ↔ ∀j<k,x.testBit (1+i+j)=mark.testBit j := by
  induction k with
  | zero => rw [scan,Nat.testBit_two_pow_sub_one,decide_eq_true l];simp
  | succ k ih =>
    rw [scan,Nat.testBit_and,Bool.and_eq_true,ih,
      Nat.testBit_xor,Nat.testBit_shiftRight,show 1+k+i=1+i+k by omega]
    have h : ((x.testBit (1+i+k) ^^ (if mark.testBit k then 0 else 2^293-1).testBit i)=true)
        ↔ x.testBit (1+i+k)=mark.testBit k := by
      cases mark.testBit k <;> cases x.testBit (1+i+k) <;>
        simp only [Bool.false_eq_true,↓reduceIte,Nat.testBit_two_pow_sub_one,decide_eq_true l] <;> simp
    rw [h]
    constructor
    · rintro ⟨a,b⟩ j v
      by_cases e : j=k
      · exact e ▸ b
      exact a _ (by omega)
    intro f
    exact ⟨fun j v => f j (by omega),f k (by omega)⟩

theorem unique (p r : Nat) (l : 1≤r) (h : r≤293) :
    (∀j : Nat,j<14 → (pair p).testBit (r+j)=mark.testBit j) ↔
      r=293 ∧ p%58=0 := by
  have f := verified ⟨p%58,by omega⟩
  have u : pair (p%58)=pair p := by
    unfold pair Plate.word
    rw [Nat.mod_mod,show (p%58+9)%58=(p+9)%58 by omega]
  dsimp only at f
  rw [u] at f
  have a := relevant (pair p) 14 (r-1) (by omega)
  rw [show 1+(r-1)=r by omega,f] at a
  rw [←a]
  split
  · rename_i t
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
    omega
  rename_i t
  simp [t]

theorem pair_bit {x : Row} {n p : Nat} (h : Stock x n p) (i : Nat) (l : i<586) :
    x (-↑(n+i:Nat))=(pair p).testBit i := by
  rw [pair,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
  by_cases a : i<293
  · rw [decide_eq_true a,decide_eq_false (by omega : ¬i≥293),Bool.false_and,
      Bool.true_and,Bool.or_false]
    exact h.first _ a
  rw [decide_eq_false a,decide_eq_true (by omega : i≥293),Bool.false_and,
    Bool.false_or,Bool.true_and,show n+i=n+293+(i-293) by omega]
  exact (h.drop 1).first _ (by change i-293<293;omega)

end Rule30.LampStop.Carrier29.Rim
