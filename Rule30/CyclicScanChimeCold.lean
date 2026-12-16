import Rule30.HiddenTileDifferencePacket
import Rule30.CyclicScanCountForce

/-! One stationary column for the unequal population test. No cold piece or cold join can produce the temporal word 000100111. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def signal (i : Nat) := (0x1c8:Nat).testBit i
def seen (x : Row) (t : Nat) := ∀ k : Fin 9, run x (t+k.val) (-4)=signal k.val
def hit (x : Row) (j : Int) := ∀ k : Fin 9, frame x k.val (j+8-↑k.val)=signal k.val
def code (n : Nat) := decide (∀ k : Fin 9,
  (roll n k.val).testBit (8-k.val)=signal k.val)

variable {x : Row} {j p l i : Int} {a b : Nat}

set_option maxHeartbeats 24000000 in
theorem internal (c : Piece) : ∀ t : Fin 17, ∀ k : Fin (span c),
    k.val+17≤span c → code (body c t.val >>> k.val)=false := by
  cases c <;> decide +kernel

set_option maxHeartbeats 24000000 in
theorem boundary (a b : Piece) : ∀ t : Fin 17, ∀ k : Fin 17, 1≤k.val →
    code ((2^(span a)*body b t.val+body a (t.val+phase b)) >>> (span a-k.val))=false := by
  cases a <;> cases b <;> decide +kernel

theorem within (w : Strip x j a b) (lo : j≤i) (hi : i+17≤j+↑a) (q : hit x i) :
    code (b >>> (i-j).toNat)=true := by
  have z (k : Nat) : Strip (frame x k) i (17-2*k) (roll (b >>> (i-j).toNat) k) := by
    induction k with
    | zero =>
      rw [Ruler.origin,roll]
      intro u hu
      rw [Nat.testBit_shiftRight,←w _ (by omega)]
      congr 1;omega
    | succ k ih =>
      rw [show 17-2*(k+1)=17-2*k-2 by omega]
      exact ih.next
  rw [code,decide_eq_true_eq]
  intro k
  have e := k.isLt
  rw [←z _ _ (by omega),show i+↑(8-k.val)=i+8-↑k.val by omega]
  exact q k

/-- Apply the idle-join argument of HiddenTile.Pace to a nine-tick
vertical trace, whose initial horizontal cone has width seventeen. -/
theorem exclude {p : Nat} {bs : List Piece} (h : Cold x j p bs)
    (i : Int) (lo : j-↑(width bs)≤i) (hi : i+17≤j) : ¬hit x i := by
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
    by_cases left : i+17≤j-↑(span b)
    · exact ih h.2 (by omega) left
    intro bad
    cases bs with
    | nil => rw [width] at lo;omega
    | cons a rest =>
      rw [Cold] at h
      have m : 17≤span a := by cases a <;> decide
      have n : 17≤span b := by cases b <;> decide
      let k := (j-↑(span b)-i).toNat
      have z := within (join h.2.1 h.1 (parts _ _).1) (by omega) (by omega) bad
      have e := boundary a b ⟨p%17,by omega⟩ ⟨k,by unfold k;omega⟩ (by dsimp;unfold k;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod,show (p%17+phase b)%17=(p+phase b)%17 by omega,
        show span a-k=(i-(j-↑(span b)-↑(span a))).toNat by unfold k;omega] at e
      exact Bool.false_ne_true (e.symm.trans z)

end Rule30.CyclicScan.Chime
