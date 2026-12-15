import Rule30.CanalAncestry
import Rule30.WatchHeadCanalRun

/-! Admission test for a proposed sender header following k quiet ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open Packet

def allow (p : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,m,v => [0,1,2,3].any fun z =>
    let a := pull v m z
    (a.testBit 0 == clock (p+k)) && (clock (p+k) || !a.testBit 1) &&
      allow p k (m+1) (a >>> 1)

variable {x : Row} {b : Int} {p t m v : Nat}

def Quiet (x : Row) (b : Int) (t : Nat) := ∀ i<t, ¬hit (run x i) b

theorem wall (l : Lower x b p) (q : Quiet x b t) : Lower (run x t) b (p+t) := by
  induction t with
  | zero => exact l
  | succ t ih =>
    rw [←Nat.add_assoc]
    exact (ih (fun i h => q i (by omega))).next (q t (by omega))

private theorem pair (x : Row) (j : Int) : ∃ z∈[0,1,2,3], Has x j 2 z := by
  refine ⟨prepend (x j) (x (j+1)).toNat,?_,?_⟩
  · cases x j <;> cases x (j+1) <;> decide
  intro i hi
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · rw [low,Int.natCast_zero,Int.add_zero]
  rw [high _ _ 0,Int.natCast_one]
  cases x (j+1) <;> decide

theorem necessary (l : Lower x b p) (q : Quiet x b t)
    (w : Has (run x t) (b+1) m v) : allow p t m v=true := by
  induction t generalizing m v with
  | zero => rfl
  | succ t ih =>
    obtain ⟨z,hz,zz⟩ := pair (run x t) (b+↑m)
    have a := reconstruct (x:=run x t) (b:=b) w zz
    have u : Quiet x b t := fun i h => q i (by omega)
    have c := (wall l u).current
    have d := q t (by omega)
    rw [allow,List.any_eq_true]
    refine ⟨z,hz,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq]
    refine ⟨⟨?_,?_⟩,ih u ?_⟩
    · simpa [c] using a 0 (by omega)
    · rw [a 1 (by omega),Int.natCast_one,←c]
      rw [hit] at d
      cases e : run x t b <;> cases f : run x t (b+1) <;> simp [e,f] at *
    intro i hi
    rw [Nat.testBit_shiftRight,a (1+i) (by omega)]
    congr 1
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
