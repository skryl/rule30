import Rule30.PentaTollEyeLatchRoute

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Two.Feedback
open Five (Held State packet)
open Station (Mode Card)
set_option Elab.async false
variable {x y z : Row} {q b r u : Bool}

/-- A connected path inside the two actual evolutions. At every hop
the cells disagree, and a flip would affect the next cell in at least
one of the two contexts. This is a local sensitivity statement. -/
inductive Trail (x y : Row) (i : Int) : Nat → Int → Prop
  | start (h : x i≠y i) : Trail x y i 0 i
  | next {t j k} (a : Trail x y i t j)
      (b : exposed (run x t) j k ∨ exposed (run y t) j k)
      (c : run x (t+1) k≠run y (t+1) k) : Trail x y i (t+1) k

variable {t : Nat} {i j : Int}

theorem follows (d : run x t j≠run y t j) :
    ∃i, x i≠y i ∧ Trail x y i t j := by
  induction t generalizing j with
  | zero => exact ⟨j,d,.start d⟩
  | succ t ih =>
    obtain ⟨k,h,b⟩ := predecessor (j:=j) (x:=run x t) (y:=run y t) d
    obtain ⟨s,f,g⟩ := ih h
    exact ⟨s,f,.next g b d⟩

theorem bounds (a : Trail x y i t j) :
    i-↑t≤j ∧ j≤i+↑t := by
  induction a with
  | start => simp
  | next _ b _ ih =>
    rcases b with (h|⟨h,_⟩|⟨h,_⟩)|(h|⟨h,_⟩|⟨h,_⟩) <;> omega


def isolated (x y : Row) : Prop := ∀i, i<0 ∨ 8≤i → x i=y i

theorem original (a : Held x z (address q b)) (d : Held y z (address q r))
    (east : ∀i≥8, x i=y i) : isolated x y := by
  intro i e
  rcases e with h|h
  · exact (a.base i h).trans (d.base i h).symm
  exact east i h

/-- Once the west agrees through site 165, an observed difference at
the aperture takes a physically distinguishable route through the
unprotected east, even if both runs started with the same east. -/
theorem transportAt (t : Nat) (s : isolated x y)
    (covered : ∀i, 133≤i → i<166 → run x t i=run y t i)
    (d : run x (t+87) 220≠run y (t+87) 220) :
    ∃i j, 0≤i ∧ i<8 ∧ 166≤j ∧ j≤307 ∧
      Trail x y i t j ∧
      Trail (run x t) (run y t) j 87 220 := by
  rw [run_add,run_add] at d
  obtain ⟨j,h,v⟩ := follows d
  obtain ⟨i,e,g⟩ := follows h
  have a : ¬ (i<0 ∨ 8≤i) := fun p => e (s _ p)
  have c : ¬ j<166 := fun p => h (covered _ (by have := bounds v; omega) p)
  have u := bounds v
  exact ⟨i,j,by omega,by omega,by omega,by omega,g,v⟩

theorem transport (s : isolated x y)
    (covered : ∀i, 133≤i → i<166 → run x 69106 i=run y 69106 i)
    (d : run x 69193 220≠run y 69193 220) :
    ∃i j, 0≤i ∧ i<8 ∧ 166≤j ∧ j≤307 ∧
      Trail x y i 69106 j ∧
      Trail (run x 69106) (run y 69106) j 87 220 := by
  exact transportAt 69106 s covered d

end Rule30.Penta.Toll.EyeLatch
