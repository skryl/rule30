import Rule30.FivePulse

/-! Sparse instruction layout and all checkpoints of a five-state pulse. -/
namespace Rule30.Pulse.Five
open Rule30.Packet

def ticks (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ticks (m+distance m) n + duration m

def width (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => distance m + width (m+distance m) n

theorem spacing (m n : Nat) : width m n + 5*n = 2*ticks m n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [ticks,width]
    have := ih (m+distance m)
    have := (gap m).2
    omega

def perm (ops : List Op) (s : State) : State := ops.foldr act s

theorem append (a b : List Op) (s : State) :
    perm (a++b) s = perm a (perm b s) := List.foldr_append

private def shifted (x : Row) (d : Int) : Row := fun j => x (j-d)

private theorem cell_shift (x : Row) (d : Int) (t : Nat) (i : Int) :
    cell (shifted x d) t i = cell x t (i-d) := by
  induction t generalizing i with
  | zero => simp [shifted]
  | succ t ih =>
    rw [tick,tick,ih,ih,ih]
    congr 2 <;> first | omega | (congr 1 <;> omega)

def prev (left : Row) (m : Nat) (q : Op) : Row :=
  fun j => block left q (j+distance m)

/-- The first instruction listed sits on the left and is the last to act.
All control blocks and the initial pulse are present from tick zero. -/
def seed (left : Row) (m : Nat) : List Op → State → Row
  | [], s => fun j => if j < 0 then left j else if j < 5 then false
                       else (word s).testBit (j-5).toNat
  | q::qs, s => shifted (seed (prev left m q) (m+distance m) qs s) (distance m)

theorem left_side (left : Row) (m : Nat) (qs : List Op) (s : State)
    (j : Int) (h : j < 0) : seed left m qs s j = left j := by
  induction qs generalizing left m j with
  | nil => simp [seed,h]
  | cons q qs ih =>
    rw [seed,shifted,ih _ _ _ (by omega),prev,Int.sub_add_cancel,block,if_pos h]

theorem outside (m : Nat) (qs : List Op) (s : State) (j : Int)
    (off : j < 0 ∨ (↑(width m qs.length):Int)+10 ≤ j) :
    seed (fun _ => false) m qs s j = false := by
  rcases off with lt|gt
  · exact left_side _ _ _ _ j lt
  suffices ∀ left : Row, seed left m qs s j = false from this _
  induction qs generalizing m j with
  | nil =>
    intro left
    rw [List.length_nil,width] at gt
    simp only [seed,if_neg (show ¬ j < 0 by omega),if_neg (show ¬ j < 5 by omega)]
    have small : word s < 2^5 := by decide +revert +kernel
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide) (show 5 ≤ (j-5).toNat by omega)))
  | cons q qs ih =>
    intro left
    rw [List.length_cons,width] at gt
    rw [seed,shifted,ih _ _ (by omega)]

theorem command (left : Row) (m : Nat) (xs ys : List Op) (s : State) (q : Op)
    (i : Nat) (hi : i < 18) :
    seed left m (xs++q::ys) s ((width m xs.length:Int)+i) = (bits q).testBit i := by
  induction xs generalizing left m with
  | nil =>
    have := (gap m).1
    rw [List.nil_append,List.length_nil,width,seed,shifted,left_side _ _ _ _ _ (by omega),
      prev,Int.sub_add_cancel]
    simp [block,show ¬ (i:Int) < 0 by omega]
  | cons a xs ih =>
    rw [List.cons_append,List.length_cons,width,seed,shifted,
      show (↑(distance m + width (m+distance m) xs.length):Int)+i-distance m =
        ↑(width (m+distance m) xs.length)+i by omega,ih]

/-- Each test reads just the corresponding raw input cell. -/
theorem test_site (left : Row) (m : Nat) (xs ys : List Op) (s : State) (b : Bool) :
    seed left m (xs++some b::ys) s ((width m xs.length:Int)+8) = b := by
  rw [show (8:Int) = ↑(8:Nat) by rfl,command _ _ _ _ _ _ _ (by decide),switch,if_pos rfl]

/-- At the end of the suffix calculation the whole earlier program
is restored. In particular no extrapolation past a finite search horizon
is needed. -/
theorem compute (left : Row) (m : Nat) (qs : List Op) (s : State) :
    Done (cell (seed left m qs s) (ticks m qs.length)) left m (perm qs s) := by
  induction qs generalizing left m with
  | nil =>
    rw [List.length_nil,ticks,start_row]
    refine ⟨fun j _ hj => left_side _ _ _ _ _ hj, ?_,canonical ?_⟩
    · intro j lo hi
      simp [seed,hi,show ¬j < 0 by omega]
    · intro i hi
      simp [seed,show ¬(5:Int)+i < 0 by omega,show ¬(5:Int)+i < 5 by omega]
      rw [show ((5:Int)+i-5).toNat = i by omega];rfl
  | cons q qs ih =>
    have prior := ih (prev left m q) (m+distance m)
    let x := cell (seed left m (q::qs) s) (ticks (m+distance m) qs.length)
    have tr (j : Int) : x j =
        cell (seed (prev left m q) (m+distance m) qs s) (ticks (m+distance m) qs.length)
          (j-distance m) := by unfold x; rw [seed,cell_shift]
    have d := gap m
    have h (j : Int) (lo : -(m:Int) ≤ j) (hi : j < 2*(duration m:Int)) :
        x j = block left q j := by
      rw [tr]
      by_cases lt : j < distance m
      · rw [prior.old _ (by omega) (by omega),prev,Int.sub_add_cancel]
      rw [prior.zero _ (by omega) (by omega),empty _ (by omega)]
    have sig : Enc x (2*(duration m:Int)) (perm qs s) := by
      obtain ⟨r,cam,fit⟩ := prior.data
      refine ⟨r,?_,fit⟩
      intro i hi
      rw [tr,show 2*(duration m:Int)+i-distance m = 5+i by omega]
      exact cam i hi
    rw [List.length_cons,ticks,step_row]
    exact receive q left h sig

private theorem read (left : Row) (m : Nat) (qs : List Op) (s : State)
    (large : 3 ≤ m) (clean : ∀ i : Int, -3 ≤ i → i < 0 → left i = false) :
    Has (cell (seed left m qs s) (ticks m qs.length+4)) (-3) 5 (word (perm qs s)) := by
  have done := compute left m qs s
  rw [step_row]
  apply travel 0 5 done.data
  intro i lo hi
  by_cases lt : i < 0
  · rw [done.old _ (by omega) lt,clean _ (by omega) lt]
  exact done.zero i (by omega) hi

theorem checkpoint (left : Row) (m : Nat) (xs ys : List Op) (s : State)
    (large : 3 ≤ m) (clean : ∀ i : Int, -3 ≤ i → i < 0 → left i = false) :
    let w := width m xs.length
    let t := ticks (m+w) ys.length
    Has (run (seed left m (xs++ys) s) (t+4)) (w+t+1:Int) 5 (word (perm ys s)) := by
  induction xs generalizing left m with
  | nil =>
    simp only [List.nil_append,List.length_nil,width,Nat.add_zero,Int.natCast_zero,Int.zero_add]
    intro i hi
    rw [read left m ys s large clean i hi,cell]
    congr 1
    omega
  | cons q xs ih =>
    have next : ∀ i : Int, -3 ≤ i → i < 0 → prev left m q i = false := by
      intro i lo hi
      have := (gap m).1
      exact empty (left:=left) (q:=q) _ (by omega)
    have ready := ih (prev left m q) (m+distance m) (by omega) next
    dsimp only [List.cons_append,List.length_cons,width] at ready ⊢
    rw [← Nat.add_assoc,seed]
    intro i hi
    rw [ready i hi]
    let t := ticks (m+distance m+width (m+distance m) xs.length) ys.length
    let z := (width (m+distance m) xs.length:Int) - 3 + i
    have e := cell_shift (seed (prev left m q) (m+distance m) (xs++ys) s)
      (distance m) (t+4) (distance m+z)
    rw [cell,cell] at e
    unfold t z at e
    refine Eq.trans ?_ (e.symm.trans ?_) <;> congr 1 <;> omega

theorem result (qs : List Op) (s : State) :
    Has (run (seed (fun _ => false) 3 qs s) (ticks 3 qs.length+4))
      ((ticks 3 qs.length:Int)+1) 5 (word (perm qs s)) := by
  simpa [width] using checkpoint (fun _ => false) 3 [] qs s (by decide) (fun _ _ _ => rfl)

end Rule30.Pulse.Five
