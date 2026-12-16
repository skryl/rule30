import Rule30.TrackQuorumPursuitFan
import Rule30.TrackQuorumFixed

/-! Any eastward unit run of length at least half the period,
rounded down, suffices to cover the entire western tail. During
the rest of the period the path may jump in either direction. -/
namespace Rule30.TrackQuorum.Pursuit
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def Off (s : Nat → Int) : Alarm := fun x t => run x t (s t)=false

variable {s : Nat → Int} {x : Row} {c cut h t n m : Nat}

theorem quiet (a : ¬Heard (Off s) cut x) : Bright x s cut :=
  fun u b => Bool.eq_not_of_ne (fun z => a ⟨u,b,z⟩)

theorem covers (p : CTS.Program) (g : ∀j : Int,j≤ -4-24*(h:Int) → Reaches s cut j) :
    Covers p (Off s) cut h := by
  intro n l d a _ x y r
  have v := TrackQuorum.bound p (24*n+d)
  by_cases x0 : Heard (Off s) cut x
  · exact .inl x0
  exact .inr (Classical.byContradiction fun y0 =>
    separate r (g _ (by unfold TrackQuorum.ray;omega)) (quiet x0) (quiet y0))

theorem cycle (e : Periodic s c m) (a : c≤t) (k : Nat) : s (t+m*k)=s t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,e.2 _ (by omega),ih]

theorem translate (e : Periodic s c m) (a : c≤t) (r : Rise s t n) (k : Nat) :
    Rise s (t+m*k) n := by
  intro d b
  rw [Nat.add_right_comm t,cycle e (by omega),cycle e a,r d b]

theorem reach (e : Periodic s c m) (a : c≤t) (r : Rise s t n) (w : m≤2*n+1)
    (j : Int) (l : j≤s t-t) : Reaches s t j := by
  let d := (s t-t-j).toNat
  let k := (d+m-1)/m
  have l₀ : m*k≤d+m-1 := Nat.mul_div_le _ _
  have l₁ : d+m-1<(k+1)*m := (Nat.div_lt_iff_lt_mul e.1).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm (k+1),Nat.mul_succ] at l₁
  have := e.1
  refine ⟨t+m*k,n,by omega,translate e a r k,?_,?_⟩ <;>
    rw [cycle e a] <;> unfold d at l₀ l₁ <;> omega

theorem sweep (p : CTS.Program) (e : Periodic s c m) (a : c≤t) (r : Rise s t n)
    (w : m≤2*n+1) (cut : Nat) : ∃h,Covers p (Off s) cut h := by
  let u := t+m*cut
  have l : cut≤u := by unfold u;have := Nat.le_mul_of_pos_left cut e.1;omega
  refine ⟨((u:Int)-s u).toNat,covers p fun j q => ?_⟩
  obtain ⟨v,d,b,g,f⟩ := reach e (by omega) (translate e a r cut) w j
    (by change j≤s u-u;omega)
  exact ⟨v,d,Nat.le_trans l b,g,f⟩

def wheel : Two.CM.Table := [.incY,.decY 0]

theorem revolving (x y : Nat) : ¬Two.CM.Terminates wheel ⟨0,x,y⟩ := by
  intro h
  obtain ⟨k,v⟩ := (Two.CM.partialRun ..).mpr h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact absurd v (show ¬2≤0 by decide)
    | 1 => exact absurd v (show ¬2≤1 by decide)
    | k+2 => exact ih k (by omega) v

/-- Arbitrarily late arming is permitted before choosing the
input. The threshold applies to both universal compiler rows. -/
theorem falseAlarms (e : Periodic s c m) (a : c≤t) (r : Rise s t n) (w : m≤2*n+1)
    (cut : Nat) : ∃N : Nat,∀x y : Nat,N≤x →
      let p := Two.CM.program wheel
      let b := Two.CM.start wheel ⟨0,x,y⟩
      ¬Two.CM.Terminates wheel ⟨0,x,y⟩ ∧
      Heard (Off s) cut (Fixed.encoding.row (Fixed.input p b)) ∧
      Heard (Off s) cut (Twin.Fixed.row p b) := by
  obtain ⟨_,v⟩ := sweep Fixed.source e a r w cut
  obtain ⟨_,u⟩ := sweep Twin.Fixed.program e a r w cut
  obtain ⟨A,f⟩ := v.fixed
  obtain ⟨B,g⟩ := u.twin
  exact ⟨A+B,fun x y l => ⟨revolving x y,f _ _ (show A≤x by omega),g _ _ (show B≤x by omega)⟩⟩

end Rule30.TrackQuorum.Pursuit
