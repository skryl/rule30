import Rule30.TwoSixValveLoaderRun
import Rule30.TwoColumn

/-!
Build the finite source one bit at a time. The packed procedure
makes no search. Each appended symbol uses a single prediction
from the current word and affects just one new western bit.
-/
namespace Rule30.Two.Six.Valve.Loader

theorem determined {x y : Row} (n : Nat) (h : ∀ j≥-2, x j=y j)
    (g : ∀ t<n, run x t (-3)=run y t (-3)) :
    ∀ j≥-2-(n:Int), x j=y j := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have t := ih (fun j l => g _ (by omega))
    intro j l
    by_cases a : -2-(n:Int)≤j
    · exact t _ a
    apply (Two.Column.edge (fun k v => t k (by omega)) n).mp
    rw [show j+↑n= -3 by omega]
    exact g n (by omega)

theorem kept (w : List Bool) (b : Bool) :
    ∀ j≥west w, (seed (w++[b])).row j=(seed w).row j := by
  apply determined w.length
  · intro j l
    rw [upper _ _ l,upper _ _ l]
  intro t l
  rw [emitted _ _ (by simp;omega),emitted w t l,List.getElem_append_left l]

def push (z : Nat × Nat) (b : Bool) : Nat × Nat :=
  let u := z.2 <<< 1
  let v := (Packet.evolve u z.1).testBit 0
  (z.1+1,if v=b then u else u ||| 2^0)

def pair (w : List Bool) := w.foldl push (0,65536)
def pack (w : List Bool) := (pair w).2

theorem pair_length (w : List Bool) : (pair w).1=w.length := by
  suffices ∀ v : List Bool, (pair v.reverse).1=v.length by
    simpa using this w.reverse
  intro v
  induction v with
  | nil => rfl
  | cons b v ih =>
    simp only [List.reverse_cons,pair,List.foldl_append,List.foldl_cons,List.foldl_nil,
      push,List.length_cons] at ih ⊢
    rw [ih]

theorem pushed (w : List Bool) (b : Bool) :
    pack (w++[b])=(push (w.length,pack w) b).2 := by
  have t : pair w=(w.length,pack w) := Prod.ext (pair_length w) rfl
  rw [pack,pair,List.foldl_append,List.foldl_cons,List.foldl_nil,←pair,t]

private theorem predicted (w : List Bool)
    (h : ∀ i, (pack w).testBit i=(seed w).row (west w+↑i)) :
    (Packet.evolve (pack w <<< 1) w.length).testBit 0=run (seed w).row w.length (-3) := by
  have t : Packet.Has (seed w).row (west w-1) (1+2*w.length) (pack w <<< 1) := by
    intro j _
    rw [Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp only [Int.natCast_zero,Int.add_zero]
      change false=row w (west w-1)
      rw [row,if_pos (by omega)]
    | succ j =>
      rw [decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,h,
        show west w-1+↑(j+1)=west w+↑j by omega]
  have e := t.after (m:=1) w.length (Nat.le_refl _) 0 (by decide)
  rw [show west w-1+↑w.length+↑(0:Nat)= -3 by unfold west;omega] at e
  exact e

private theorem last (w : List Bool) (b : Bool) :
    (seed (w++[b])).row (west w-1)=false ↔ run (seed w).row w.length (-3)=b := by
  have h := Two.Column.edge (i:=west w-1) (fun j l => kept w b j (by omega)) w.length
  have g : (seed w).row (west w-1)=false := by
    change row w _=_
    rw [row,if_pos (by omega)]
  rw [show west w-1+↑w.length= -3 by unfold west;omega,
    emitted _ _ (by simp),List.getElem_append_right (Nat.le_refl _),g] at h
  simp only [Nat.sub_self,List.getElem_cons_zero] at h
  exact h.symm.trans eq_comm

theorem packed (w : List Bool) :
    ∀ i, (pack w).testBit i=(seed w).row (west w+↑i) := by
  suffices ∀ v : List Bool, ∀ i, (pack v.reverse).testBit i=
      (seed v.reverse).row (west v.reverse+↑i) by
    simpa using this w.reverse
  intro v
  induction v with
  | nil =>
    intro i
    rw [List.reverse_nil,upper _ _ (by simp [west];omega),
      show pack []=2^16 from rfl,Nat.testBit_two_pow,Transit.Post.marker]
    exact decide_eq_decide.mpr (by simp [west];omega)
  | cons b v ih =>
    intro i
    rw [List.reverse_cons,pushed,push]
    have g := predicted v.reverse ih
    have e : west (v.reverse++[b])=west v.reverse-1 := by
      simp only [west,List.length_append,List.length_singleton];omega
    dsimp only
    rw [e]
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero]
      split
      next y =>
        rw [Nat.testBit_shiftLeft]
        exact ((last v.reverse b).mpr (g.symm.trans y)).symm
      next y =>
        rw [Nat.testBit_or,Nat.testBit_two_pow,decide_eq_true rfl,Bool.or_true]
        symm
        cases f : (seed (v.reverse++[b])).row (west v.reverse-1) with
        | true => rfl
        | false => exact False.elim (y (g.trans ((last _ b).mp f)))
    | succ i =>
      rw [show west v.reverse-1+↑(i+1)=west v.reverse+↑i by omega,
        kept _ _ _ (by omega),←ih]
      split
      · rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
      rw [Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.or_false,
        Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]

end Rule30.Two.Six.Valve.Loader
