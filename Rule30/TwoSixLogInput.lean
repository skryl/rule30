import Rule30.TwoSixLogWrite

/-!
Load the first record only, between two blank tails. The raw
header can be empty, or carry the complete instruction table.
-/
namespace Rule30.Two.Six.Log
open Ray.Field (Board Calibrated board kept edge)
open Transit.Post (ray rays)

def bits (head : List Bool) (w : List Nat) :=
  head ++ List.ofFn (fun j : Fin (3*(w.length+1)) =>
    (w[j.val/3]?.getD 7).testBit (j.val%3))

def setup (head : List Bool) (w : List Nat) := board (bits head w)

variable {w : List Nat} {head : List Bool}

theorem size (head : List Bool) (w : List Nat) :
    (bits head w).length=head.length+3*(w.length+1) := by simp only [bits,List.length_append,List.length_ofFn]

private theorem higher {b : List Bool} {i : Nat} (a : i<b.length) :
    ray (b.length-1)≤ray i := by
  rcases Nat.eq_or_lt_of_le (show i≤b.length-1 by omega) with d|d
  · rw [d];exact Int.le_refl _
  exact Int.le_of_lt (rays.earlier d)

theorem calibration (head : List Bool) (a : 0<w.length) : Calibrated (setup head w) := by
  have b := higher (i:=5) (b:=bits head w) (by rw [size];omega)
  rw [Ray.positions.2.2] at b
  exact ⟨⟨_,fun j l => kept _ _ (by omega)⟩,
    ⟨_,by simp only [setup,board,Ray.Field.left];omega,edge _⟩⟩

theorem sample (a : 0<w.length) (j : Nat) (l : j<(bits head w).length) :
    (setup head w).read j=(bits head w)[j] := by
  let b := bits head w
  have z := higher l
  have u := (Ray.lock 0 (fun i => b[i]?.getD false) b.length).2 j l
  simp only [Nat.zero_add,Ray.raw,b,List.getElem?_eq_getElem l,Option.getD_some] at u
  rw [Board.read,(calibration _ a).agreement (Ray.Stored.phase b) j
    (fun v g => kept _ _ (Int.le_trans z g)),setup,kept _ _ z]
  exact u

theorem header (head : List Bool) (a : 0<w.length) (j : Nat) (l : j<head.length) :
    (setup head w).read j=head[j] := by
  rw [sample a j (by rw [size];omega)]
  simp only [bits,List.getElem_append_left l]

private theorem triple_at (head : List Bool) (a : 0<w.length)
    (j : Nat) (l : j≤w.length) (k : Nat) (b : k<3) :
    (setup head w).read (address head.length j+k)=(w[j]?.getD 7).testBit k := by
  rw [sample a _ (by rw [size];unfold address;omega)]
  simp only [bits]
  rw [List.getElem_append_right (by unfold address;omega),List.getElem_ofFn]
  simp only [address]
  rw [show (head.length+3*j+k-head.length)/3=j by omega,
    show (head.length+3*j+k-head.length)%3=k by omega]

theorem written (head : List Bool) (a : 0<w.length) (b : legal w) :
    Holds (setup head w) head.length w := by
  have e (j : Nat) (l : j≤w.length) :
      cell (setup head w) head.length j=w[j]?.getD 7 := by
    let u := address head.length j
    let x := setup head w
    change triple (x.read (u+0)) (x.read (u+1)) (x.read (u+2))=_
    have g := triple_at head a j l
    unfold x u
    rw [g _ (by decide),g _ (by decide),g _ (by decide)]
    apply decode
    by_cases c : j<w.length
    · rw [List.getElem?_eq_getElem c,Option.getD_some]
      exact Nat.lt_trans (b _ (List.getElem_mem c)) (by decide)
    rw [List.getElem?_eq_none (by omega)];decide
  refine ⟨calibration _ a,b,?_,?_⟩
  · intro j l
    rw [e _ (by omega),List.getElem?_eq_getElem l,Option.getD_some]
  rw [e _ (by omega),List.getElem?_eq_none (by omega)];rfl

end Rule30.Two.Six.Log
