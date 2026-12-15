import Rule30.ForwardLoomGridBounds

/-! Every negative gate lies inside an actual Queue wait after
at least one pass over new writes. Both neighboring legal launches
are within the range of calibrated low cells. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state elapsed reaches)
open Rotor.Front.Pair.Compass.Queue (launch body limit)
open Spark.Source (program)

def phaseEnd (n i j : Nat) := base n i+(model n i j).row.tape.length

theorem halfPass (x : Runs) : 2*x.down.sum≤x.sum+6 := by
  simp only [Runs.sum,Runs.down];omega

variable (n : Nat) {i j : Nat}

theorem firstPass (h : i≤n) (l : j≤n) :
    size n<phaseEnd n i j ∧
    phaseEnd n i j+(state program (input n i j) (phaseEnd n i j)).tape.length+1≤index n i := by
  have a := valid n h l
  rw [phaseEnd,rest n h l,(model n i j).one a]
  have p := (model n i j).width a
  have q := (model n i j).down.width ((model n i j).preserved a)
  have b := halfPass (model n i j)
  rw [sum] at b p
  have := le n h;have := pos n
  unfold size base count index
  omega

theorem afterPass (h : i≤n) (l : j≤n) : stamp n i j (phaseEnd n i j)<ticks n i := by
  rw [stamp,period,timing n h]
  apply faster n l h
  let v := input n i j
  let k := phaseEnd n i j
  have a : k+(state program v k).tape.length+1≤index n i := (firstPass n h l).2
  have p : 8*elapsed program v k≤2^(3*index n i) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.sub_le _ _))
    apply Nat.le_trans (Nat.mul_le_mul_left 8 (Rotor.Front.Pair.Compass.Queue.range _ _).2)
    rw [limit,show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 8*diag n i≤2^(3*index n i) := runway n i (lengthIn n h h)
  have := arrival n h;have := Nat.two_pow_pos (3*index n i)
  change 4*elapsed program v k<age n i
  omega

theorem beforeLast (h : i≤n) (l : j≤n) (b : j≠i) : ticks n i<stamp n i j (index n i) := by
  rw [stamp,period,timing n h]
  apply faster n h l
  have g := (reaches (earlier n h l)).2
  have a := permanent n h l b (index n i)
  have p : 8*launch 0 (input n i j)≤2^(3*index n i) := runway n i (lengthIn n h l)
  have := arrival n h;have := Nat.two_pow_pos (3*index n i)
  cases e : (state program (input n i j) (index n i)).tape with
  | nil => exact False.elim (a e)
  | cons k w =>
    rw [e,Rotor.Front.Pair.Compass.Queue.formula (3*index n i) (k::w),body] at g
    have q := Nat.mul_le_mul_left (2^(3*index n i)) (show 5≤4+2*k.toNat+8*body w+1 by omega)
    omega

private theorem bracket (f : Nat → Nat) {m k t : Nat} (a : f m<t) (b : t<f k)
    (l : m≤k) (e : ∀i,f i≠t) : ∃i,m≤i ∧ i<k ∧ f i<t ∧ t<f (i+1) := by
  induction k with
  | zero => rw [show m=0 by omega] at a;omega
  | succ k ih =>
    have d : m≤k := by
      apply Nat.le_of_not_gt
      intro h
      rw [show m=k+1 by omega] at a;omega
    rcases Nat.lt_or_gt_of_ne (e k) with u|u
    · exact ⟨k,d,by omega,u,b⟩
    obtain ⟨i,h,v,p,q⟩ := ih u d
    exact ⟨i,h,by omega,p,q⟩

theorem crossing (h : i≤n) (l : j≤n) (b : j≠i) :
    ∃k,phaseEnd n i j≤k ∧ k<index n i ∧ stamp n i j k<ticks n i ∧ ticks n i<stamp n i j (k+1) :=
  bracket _ (afterPass n h l) (beforeLast n h l b) (have := firstPass n h l;by omega)
    (wrong n h l b)

end Rule30.ForwardLoom.Grid
