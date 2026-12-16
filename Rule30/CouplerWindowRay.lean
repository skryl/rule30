import Rule30.CouplerWindowMarker

/-! A contact incoming along the fastest westbound light-cone edge
requires every intervening center to be low. Pull such a diagonal
back in time, imposing darkness at the station. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Ancestry
namespace Window

def ZeroRay (x : Row) (b : Int) (n : Nat) :=
  ∀ i<n, run x i (b+↑(n-i:Nat))=false

private def past (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,m,v => [0,1,2,3].any fun z =>
      let a := pull v m z
      (decide (k<3) || !z.testBit 1) &&
        (a.testBit 0 == clock (p+k)) && (clock (p+k) || !a.testBit 1) &&
        past p k (m+1) (a >>> 1)

private theorem computed : past 11 12 1 0=false := by decide +kernel

variable {x : Row} {b : Int} {n z p m : Nat}

private theorem bits (x : Row) (b : Int) :
    ∃ z∈[0,1,2,3], Has x b 2 z := by
  refine ⟨prepend (x b) (x (b+1)).toNat,?_,?_⟩
  · cases x b <;> cases x (b+1) <;> decide
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · rw [Ancestry.low,Int.natCast_zero,Int.add_zero]
  rw [Ancestry.high _ _ 0,Int.natCast_one]
  cases x (b+1) <;> decide

private theorem backwards (l : Lower x b p) (q : Quiet x b n)
    (w : Has (run x n) (b+1) m z)
    (e : ∀ i, 3≤i → i<n → run x i (b+↑(m+n-i:Nat))=false) :
    past p n m z=true := by
  induction n generalizing m z with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v,hv,r⟩ := bits (run x n) (b+↑m)
    have a := reconstruct (x:=run x n) (b:=b) w r
    have s : Quiet x b n := fun i u => q i (by omega)
    have c := (wall l s).current
    rw [past,List.any_eq_true]
    refine ⟨v,hv,?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,ih s ?_ ?_⟩
    · by_cases h : n<3
      · exact .inl h
      right
      rw [r 1 (by decide),show b+↑m+↑(1:Nat)=b+↑(m+(n+1)-n:Nat) by omega]
      exact e n (by omega) (by omega)
    · simpa [c] using a 0 (by omega)
    · rw [a 1 (by omega),Int.natCast_one,←c]
      have f := q n (by omega)
      rw [hit] at f
      cases j : run x n b <;> cases k : run x n (b+1) <;> simp [j,k] at *
    · intro i hi
      rw [Nat.testBit_shiftRight,a (1+i) (by omega)]
      congr 1
      omega
    intro i u v
    rw [show m+1+n-i=m+(n+1)-i by omega]
    exact e i u (by omega)

theorem blocked (l : Lower x b 11) (q : Quiet x b 12) :
    ¬ZeroRay (run x 3) b 10 := by
  intro e
  have low (i : Nat) (u : 3≤i) (v : i≤12) :
      run x i (b+↑(1+12-i:Nat))=false := by
    rw [show i=3+(i-3) by omega,run_add,
      show 1+12-(3+(i-3))=10-(i-3) by omega]
    exact e (i-3) (by omega)
  have w : Has (run x 12) (b+1) 1 0 := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    exact (low 12 (by decide) (by decide)).symm
  have a := backwards l q w (fun i u v => low i u (by omega))
  exact Bool.false_ne_true (computed.symm.trans a)

end Window
end Rule30.Coupler
