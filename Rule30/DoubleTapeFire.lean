import Rule30.DoubleTapeDownstream

/-! Positive and zero phases of one countdown separate at arbitrarily
deep carry digits. Initially both lower half-rows are the same stock.
The phases differ within a finite band that includes the actual zero
report. The delay is common to both runs. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler
open Transit.Front (Rays)

variable {x : Row} {N : Nat} {r : Nat → Int}

/-- A single step of the fast clock must eventually be distinguishable
on each slow digit. The distinction recurs every slow half-period. -/
theorem pulse (v : Rays x (2020*N) r) (u k : Nat)
    (initial : frame x u (r k)=frame x (u+2020) (r k)) :
    ∃ m, 0<m ∧ m<N*2^k ∧
      ∀ l : Nat, let t := 2020*m+2020*N*2^k*l
        frame (frame x u) t (r k) ≠ frame (frame x (u+2020)) t (r k) := by
  let q := fun m : Nat => frame x (u+2020*m) (r k)
  have last : q (N*2^k)≠q 0 := by
    unfold q
    rw [Nat.mul_zero,Nat.add_zero,←Nat.mul_assoc,v.flip]
    simp
  have someStep : ∃ m, m<N*2^k ∧ q m≠q (m+1) := by
    apply Classical.byContradiction
    intro absent
    have same (m : Nat) (le : m≤N*2^k) : q m=q 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have e : q m=q (m+1) := Classical.byContradiction
          (fun ne => absent ⟨m,by omega,ne⟩)
        rw [←e,ih (by omega)]
    exact last (same _ (by omega))
  obtain ⟨m,lt,ne⟩ := someStep
  have start : 0<m := by
    by_cases zero : m=0
    · subst m
      simp [q,initial] at ne
    omega
  refine ⟨m,start,lt,?_⟩
  intro l
  dsimp only
  rw [← add,← add x (u+2020),
    show u+2020+(2020*m+2020*N*2^k*l)=u+2020*(m+1)+2020*N*2^k*l by omega,
    ←Nat.add_assoc]
  induction l with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    exact ne
  | succ l ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc (u+2020*(m+1)),v.flip,v.flip]
    exact fun eq => ih (Bool.not_inj eq)

private theorem stockHigh (w a n c : Nat) (d : Bool) :
    Returns (triple w a n 1 c false false d) (rightCell (dock w) 1+1) 2020 := by
  apply stockReturn
  intro j hj
  have pos : (0:Int)≤↑(2^n:Nat) := Int.ofNat_nonneg _
  have l : lower w n≤j := by unfold lower leftCell;unfold rightCell dock at hj;omega
  have e : dock w≤j := by unfold rightCell at hj;omega
  simp only [triple,stack,if_neg (by omega : ¬j<lower w n-5),if_neg (by omega : ¬j<lower w n)]
  change (if j<dock w then _ else accumulator w w 1 false false j)=_
  rw [if_neg (by omega)]
  simp only [accumulator,loaded,board,clear,armed,
    if_neg (by omega : j≠dock w-5),if_neg (by omega : j≠dock w-4),
    if_neg (by omega : j≠dock w-3),if_neg (by omega : j≠dock w-2),
    if_neg (by omega : j≠dock w-1),if_neg (by omega : j≠rightCell (dock w) 1),
    if_neg (by unfold leftCell;unfold dock at e;omega : j≠leftCell w)]

/-- These are two actual phases on the same orbit, with no intervention.
At the higher station the B=1 sweep reports positive and then zero.
The entire sufficiently low half-row initially agrees. Every sufficiently
deep carry digit later distinguishes the two phases at common delays. -/
theorem fire (w a n c : Nat) (d : Bool) (room : a+9*2^n+9≤w) (lt : c<2^n) :
    let x := triple w a n 1 c false false d
    let pos := frame x 1871
    let zero := frame x 3891
    let t := period w n 1
    pos (dock w-1)=false ∧ zero (dock w-1)=true ∧
    (∀ j, j<leftCell a-7782 ∨ rightCell (dock w) 1<j → pos j=zero j) ∧
    ∃ r K, Rays x t r ∧ ∀ k≥K,
      r k<leftCell a-7782 ∧
      ∃ m, 0<m ∧ m<2^depth w n 1*2^k ∧
        ∀ l : Nat, let delay := 2020*m+t*2^k*l
          frame pos delay (r k)≠frame zero delay (r k) := by
  let x := triple w a n 1 c false false d
  have h := (triple.start w a n 1 c false false d room lt).1
  have same (j : Int) (out : j<leftCell a-7782 ∨ rightCell (dock w) 1<j) :
      frame x 1871 j=frame x 3891 j := by
    rcases out with lo|hi
    · have early (t : Nat) (ht : t≤3891) : frame x t j=stock t j := by
        have eq : frame x t j=frame (stock 0) t j :=
          light_cone (fun k _ bound => h.left.gap.1 k (by omega))
        rw [eq,phase,Nat.zero_add]
      rw [early 1871 (by omega),early 3891 (by omega),stock,stock]
      exact bit.same (by omega)
    have v := Ruler.same (stockHigh w a n c d) 1871 j (by omega)
    rw [←add] at v
    exact v.symm
  refine ⟨?_,?_,same,?_⟩
  · rw [frame,show dock w-1+↑(1871:Nat)=dock w+1870 by omega]
    exact h.right.write.2.2.2
  · rw [frame,show dock w-1+↑(3891:Nat)=dock w+2020*↑(1:Nat)+1870 by omega,
      show (3891:Nat)=2020*1+1871 by decide,run_add]
    exact (h.right.step 1 (by decide)).write.2.2.2
  obtain ⟨r,v,_,_⟩ := cycles w a n 1 c false false d room lt
  refine ⟨r,(r 0-leftCell a+7783).toNat,v,?_⟩
  intro k hk
  have low : r k<leftCell a-7782 := by have := v.upper k;omega
  exact ⟨low,pulse (N:=2^depth w n 1) v 1871 k (same _ (.inl low))⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
