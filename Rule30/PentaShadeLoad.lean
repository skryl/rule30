import Rule30.PentaVeilUniversal
import Rule30.DoubleRelayBobbinTrackRetrySparseTiming

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

/-- A raw bit of the installed board. No simulation of the tag table
is used to select this bit. -/
def carrier (q : Panel) (s i : Nat) := q.stream s (q.tap (rank i))

theorem flip (q : Panel) (s i : Nat) :
    carrier q (s+2*8^i) i=(!carrier q s i) := by
  rw [carrier,carrier,←Veil.scale,←Nat.mul_one (2^(rank i)),q.stride]
  simp

theorem hold (q : Panel) (s : Nat) (h : i<j) :
    carrier q (s+2*8^j) i=carrier q s i := by
  rw [carrier,carrier,←Veil.scale,←Nat.mul_one (2^(rank j))]
  exact q.periodic _ _ _ _ (q.decreasing (by unfold rank;omega))

theorem lower (q : Panel) (s : Nat) (h : i<j) :
    carrier q (s+8^j) i=carrier q s i := by
  rw [carrier,carrier,←Veil.Boot.size,←Nat.mul_one (2^(Veil.Boot.ray j))]
  exact q.periodic _ _ _ _ (q.decreasing (by unfold rank Veil.Boot.ray;omega))

open Veil.Boot (flag last mark below still)

/-- w determines the unary terminator, v supplies all desired voltages.
In applications v is the concatenation of w and a freely chosen suffix. -/
def load (q : Panel) (w v : Word) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let s := mark q w (load q w v i) i
    if carrier q s i=v.getD i false then s else s+2*8^i

theorem load_ok (q : Panel) (w v : Word) (k : Nat) :
    load q w v k ≤ 3*R k ∧ ∀ i<k,
    flag q (load q w v k) i=last w.length i ∧
    carrier q (load q w v k) i=v.getD i false := by
  induction k with
  | zero => simp [load,R]
  | succ k ih =>
    let s := mark q w (load q w v k) k
    have a := Nat.pow_pos (a:=8) (n:=k) (by decide)
    have b : s≤3*R k+8^k := by unfold s mark;split <;> omega
    have c : flag q s k=last w.length k := by
      unfold s mark
      split
      · assumption
      · rename_i h
        rw [Veil.Boot.flip]
        exact (Bool.eq_not_of_ne (Ne.symm h)).symm
    have d (i : Nat) (l : i<k) :
        flag q s i=last w.length i ∧ carrier q s i=v.getD i false := by
      unfold s mark
      split
      · exact ih.2 _ l
      · rw [Veil.Boot.below q _ _ _ l,lower q _ l]
        exact ih.2 _ l
    rw [load,R]
    change (if carrier q s k=v.getD k false then s else s+2*8^k) ≤ _ ∧ _
    split
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
      · exact ⟨c,h⟩
      · exact d i u
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rw [still q _ _ _ (Nat.le_of_lt_succ l)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
      · rw [flip]
        exact ⟨c,(Bool.eq_not_of_ne (Ne.symm h)).symm⟩
      · rw [hold q _ u]
        exact d i u

def seed (q : Panel) (w z : Word) := load q w (w++z) (w++z).length
def row (q : Panel) (w z : Word) := q.stream (seed q w z)

theorem limit (q : Panel) (w z : Word) :
    seed q w z ≤ 3*R (w++z).length := (load_ok ..).1

theorem given (q : Panel) (w z : Word) (e : i<(w++z).length) :
    carrier q (seed q w z) i=(w++z)[i] := by
  rw [seed,((load_ok q w (w++z) (w++z).length).2 i e).2,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e]
  rfl

end Rule30.Penta.Shade
