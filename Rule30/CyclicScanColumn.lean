import Rule30.CyclicScanCorrect

/-! A seven-tick single-site test on the same orbit. Its full cone
is only thirteen sites. Check every possible position in an idle
piece and across every possible join. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

namespace Column

def seen (x : Row) (t : Nat) := ∀ k : Fin 7, run x (t+k.val) (-13)=decide (k.val=3)
def hit (x : Row) (j : Int) := ∀ k : Fin 7, frame x k.val (j+6-↑k.val)=decide (k.val=3)
def code (n : Nat) := decide (∀ k : Fin 7,
  (roll n k.val).testBit (6-k.val)=decide (k.val=3))

variable {x : Row} {j p l i : Int} {a b : Nat}

set_option maxHeartbeats 10000000 in
theorem internal (c : Piece) : ∀ t : Fin 17, ∀ k : Fin (span c),
    k.val+13≤span c → code (body c t.val >>> k.val)=false := by
  cases c <;> decide +kernel

set_option maxHeartbeats 12000000 in
theorem boundary (a b : Piece) : ∀ t : Fin 17, ∀ k : Fin 13, 1≤k.val →
    code ((2^(span a)*body b t.val+body a (t.val+phase b)) >>> (span a-k.val))=false := by
  cases a <;> cases b <;> decide +kernel

theorem within (w : Strip x j a b) (lo : j≤i) (hi : i+13≤j+↑a) (q : hit x i) :
    code (b >>> (i-j).toNat)=true := by
  have z (k : Nat) : Strip (frame x k) i (13-2*k) (roll (b >>> (i-j).toNat) k) := by
    induction k with
    | zero =>
      rw [Ruler.origin,roll]
      intro u hu
      rw [Nat.testBit_shiftRight,←w _ (by omega)]
      congr 1;omega
    | succ k ih =>
      rw [show 13-2*(k+1)=13-2*k-2 by omega]
      exact ih.next
  rw [code,decide_eq_true_eq]
  intro k
  have e := k.isLt
  rw [←z _ _ (by omega),show i+↑(6-k.val)=i+6-↑k.val by omega]
  exact q k

/-- Apply the idle-join argument of HiddenTile.Pace to a seven-tick
vertical trace, whose initial horizontal cone has width thirteen. -/
theorem exclude {p : Nat} {bs : List Piece} (h : Cold x j p bs)
    (i : Int) (lo : j-↑(width bs)≤i) (hi : i+13≤j) : ¬hit x i := by
  induction bs generalizing j p with
  | nil => rw [width] at lo;omega
  | cons b bs ih =>
    rw [width] at lo
    rw [Cold] at h
    by_cases right : j-↑(span b)≤i
    · intro bad
      have z := within h.1 right (by omega) bad
      have e := internal b ⟨p%17,by omega⟩ ⟨(i-(j-↑(span b))).toNat,by omega⟩
        (by dsimp;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod] at e
      exact Bool.false_ne_true (e.symm.trans z)
    by_cases left : i+13≤j-↑(span b)
    · exact ih h.2 (by omega) left
    intro bad
    cases bs with
    | nil => rw [width] at lo;omega
    | cons a rest =>
      rw [Cold] at h
      have m : 13≤span a := by cases a <;> decide
      have n : 13≤span b := by cases b <;> decide
      let k := (j-↑(span b)-i).toNat
      have z := within (join h.2.1 h.1 (parts _ _).1) (by omega) (by omega) bad
      have e := boundary a b ⟨p%17,by omega⟩ ⟨k,by unfold k;omega⟩ (by dsimp;unfold k;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod,show (p%17+phase b)%17=(p+phase b)%17 by omega,
        show span a-k=(i-(j-↑(span b)-↑(span a))).toNat by unfold k;omega] at e
      exact Bool.false_ne_true (e.symm.trans z)

end Column

end Rule30.CyclicScan
