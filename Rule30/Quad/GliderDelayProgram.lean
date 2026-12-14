import Rule30.Quad.GliderDelayLoop

/-!
The finite-input version uses blank exteriors. A single preparation
works for the complete family of words of a given length and for all
requested levels up to a chosen maximum. A zero test also supports
an independently supplied bit at a common physical address.
-/
namespace Rule30.Quad.Glider.Delay
open Ruler
open HeadContact (Reaches)

variable {w : List Bool} {k B i l : Nat}

/-- Flipping the supplied bit changes exactly one initial cell, at
the same moving coordinate as the eventual contact. -/
theorem independent (w : List Bool) (k : Nat) (pos : 0<B) (b : Bool) (v : Row) (j : Int) :
    start w (config w.length k B b v) j≠start w (config w.length k B (!b) v) j ↔
    j= -(B:Int) := by
  let x := config w.length k B b v
  let y := config w.length k B (!b) v
  let t := target w.length k
  have hi : ∀ j≥0,x j=y j := fun j h =>
    (high _ _ _ _ _ j h).trans (high _ _ _ _ _ j h).symm
  have result : Rightmost (frame x t) (frame y t) (-(B:Int)) := by
    constructor
    · unfold x y t config
      rw [programmed _ _ _ _ _ _ (Int.le_refl _) (by omega),
        programmed _ _ _ _ _ _ (Int.le_refl _) (by omega)]
      simp [cell]
    intro i gt
    by_cases a : i≥0
    · exact same hi _ _ a
    unfold x y t config
    rw [programmed _ _ _ _ _ _ (by omega) (by omega),programmed _ _ _ _ _ _ (by omega) (by omega),
      cell,cell,if_neg (by omega),if_neg (by omega)]
  have ne : x≠y := by intro e;rw [e] at result;exact result.1 rfl
  obtain ⟨i,p⟩ := exists_rightmost (r:=0) ne (fun j h => hi j (by omega))
  have head : Rightmost x y (-(B:Int)) := by rw [result.unique (front p t)];exact p
  by_cases a : j<0
  · rw [start,start,if_pos a,if_pos a]
    constructor
    · intro h
      by_cases top : j> -(B:Int)
      · exact (h (head.2 j top)).elim
      by_cases low : j< -(B:Int)
      · rw [config,config,prepare,prepare,if_pos low,if_pos low] at h
        contradiction
      omega
    intro e
    rw [e]
    exact head.1
  rw [start,start,if_neg a,if_neg a]
  simp [show j≠ -(B:Int) by omega]

def reserve (n i : Nat) := 2*period n i

theorem fits (w : List Bool) (h : l≤i) : depth w l<reserve w.length i := by
  have a := (depth_bounds w i).2
  rcases Nat.eq_or_lt_of_le h with e|lt
  · rw [e]
    exact a
  exact Nat.lt_trans (depth_grows w lt) a

/-- On a match, one physical input supplies all these recurring
contacts. Neither the preparation nor the recurrence times use the
particular input word. -/
theorem levels (ok : count w=k) (h : l≤i) (b : Bool) (v : Row) (r : Nat) :
    Cycle w k (reserve w.length i) b v l r (depth w l) (decide (r%2=1)) := by
  have room := fits w h
  have a := loop ok (Nat.le_of_lt room) b v r
  simpa only [cell,if_neg (by omega : -(depth w l:Int)≠ -(reserve w.length i:Int)),
    Bool.false_xor] using a

theorem access (small : k≤w.length) (low : 92*w.length≤l) (h : l≤i)
    (b : Bool) (v : Row) (r : Nat) :
    Reaches (visit w k (reserve w.length i) b v l r) 0 (depth w l) ↔ count w=k := by
  constructor
  · intro reach
    by_cases ok : count w=k
    · exact ok
    obtain ⟨j,m,gap,hi⟩ := discrepancy small ok
    have t := (depth_bounds w l).1
    have u := fits w h
    have a := (miss gap (B:=reserve w.length i) (by omega) b v l r (by omega)).1
    have q := reach (address j) (positive _) (by omega)
    rw [a.2] at q
    contradiction
  intro ok
  exact (levels ok h b v r).reach

def zeroDepth (n i : Nat) := depth (List.replicate n false) i

theorem zeroDepth_gt (n i : Nat) : i<zeroDepth n i :=
  (depth_bounds (List.replicate n false) i).1

private theorem allZero (ok : count w=0) : w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp [count] at ok
    | false =>
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons false) (ih (by simpa [count] using ok))

/-- The address here is fixed by length and level only. The stored
bit can be either value and is reused on every subsequent access. -/
theorem zeroLoop (ok : count w=0) (i : Nat) (b : Bool) (v : Row) (r : Nat) :
    Cycle w 0 (zeroDepth w.length i) b v i r (zeroDepth w.length i)
      (b ^^ decide (r%2=1)) := by
  have a : depth w i=zeroDepth w.length i := congrArg (fun z => depth z i) (allZero ok)
  have c := loop ok (Nat.le_of_eq a) b v r
  rwa [a,cell,if_pos rfl] at c

theorem zeroTest (low : 92*w.length≤i) (b : Bool) (v : Row) (r : Nat) :
    Reaches (visit w 0 (zeroDepth w.length i) b v i r) 0 (zeroDepth w.length i) ↔
      count w=0 := by
  constructor
  · intro h
    by_cases ok : count w=0
    · exact ok
    exact (denied (Nat.zero_le _) ok (Nat.le_trans low (Nat.le_of_lt (zeroDepth_gt _ _)))
      b v i r low h).elim
  intro ok
  exact (zeroLoop ok i b v r).reach

end Rule30.Quad.Glider.Delay
