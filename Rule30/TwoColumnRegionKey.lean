import Rule30.TwoColumnRegionGraph

/-! A component has a unique key. Count the reachable labels and
break ties with the first mutually reachable label. Labels with
no path to HALT can all share key zero, as can HALT itself. -/
namespace Rule30.Two.Column.Path.Region.Graph
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {q i j k : Label m} {n : Nat}

def active (p : Table m) (i : Label m) :=
  decide (p i≠.halt) && (forward p i).any (fun j => decide (p j=.halt))

theorem live : active p i=true ↔ p i≠.halt ∧ ∃ j, Visits p i j ∧ p j=.halt := by
  simp only [active,Bool.and_eq_true,List.any_eq_true,correct,decide_eq_true_eq]

theorem stays (a : Visits p i j) (v : p i=.halt) : i=j := by
  induction a with
  | here => rfl
  | go _ e ih =>
    rw [←ih] at e
    simpa [edge,next,step,v] using e

theorem back (a : Visits p i j) (v : active p j=true) : active p i=true := by
  obtain ⟨d,k,e,f⟩ := live.mp v
  exact live.mpr ⟨fun h => d ((stays a h) ▸ h),k,a.trans e,f⟩

def same (p : Table m) (i j : Label m) :=
  (forward p i).contains j && (forward p j).contains i

theorem together : same p i j=true ↔ Visits p i j ∧ Visits p j i := by
  simp [same,correct]

def leader (p : Table m) (i : Label m) :=
  ((Paths.labels m).find? (same p i)).getD i

theorem member (p : Table m) (i : Label m) :
    Visits p i (leader p i) ∧ Visits p (leader p i) i := by
  apply together.mp
  unfold leader
  cases e : (Paths.labels m).find? (same p i) with
  | none => exact together.mpr ⟨.here,.here⟩
  | some j => exact List.find?_some e

theorem coincide (a : Visits p i j) (b : Visits p j i) : leader p i=leader p j := by
  have h : same p i=same p j := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [together,together]
    exact ⟨fun ⟨u,v⟩ => ⟨b.trans u,v.trans a⟩,fun ⟨u,v⟩ => ⟨a.trans u,v.trans b⟩⟩
  rw [leader,leader,h]
  cases e : (Paths.labels m).find? (same p j) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp e j (Pool.label_mem _))
      (together.mpr ⟨.here,.here⟩))
  | some => rfl

theorem inclusion (a : Visits p i j) (k : Label m) (w : k∈forward p j) :
    k∈forward p i := correct.mpr (a.trans (correct.mp w))

theorem count (a : Visits p i j) : (forward p j).length≤(forward p i).length :=
  Pool.length_le (unique p j _) (inclusion a)

theorem fewer (a : Visits p i j) (b : ¬Visits p j i) :
    (forward p j).length<(forward p i).length :=
  strict (unique p j _) (inclusion a) (correct.mpr (.here (q:=i))) (fun e => b (correct.mp e))

def key (p : Table m) (q : Label m) :=
  if active p q then (forward p q).length*(m+1)+(leader p q).val+1 else 0

theorem on (p : Table m) (i : Label m) : 0<key p i ↔ active p i=true := by
  cases v : active p i <;> simp [key,v]

theorem apart (a : Visits p i j) (b : ¬Visits p j i) (u : active p j=true) :
    key p j<key p i := by
  have h := Nat.mul_le_mul_right (m+1) (fewer a b)
  rw [Nat.succ_mul] at h
  have l := (leader p j).isLt
  simp only [key,u,back a u,if_true]
  omega

theorem equal (a : Visits p i j) (b : Visits p j i) : key p i=key p j := by
  have v := Nat.le_antisymm (count b) (count a)
  have w := Bool.eq_iff_iff.mpr ⟨back b,back a⟩
  simp only [key,v,w,coincide a b]

theorem descends (a : Visits p i j) : key p j≤key p i := by
  by_cases u : active p j=true
  · by_cases b : Visits p j i
    · exact Nat.le_of_eq (equal a b).symm
    exact Nat.le_of_lt (apart a b u)
  simp [key,u]

theorem component (a : key p i=key p j) (v : active p j=true) :
    Visits p i j ∧ Visits p j i := by
  have u := (on p i).mp (a.symm ▸ (on p j).mpr v)
  simp only [key,u,v,if_true] at a
  have w : leader p i=leader p j := by
    apply Fin.ext
    have f := (leader p i).isLt
    have g := (leader p j).isLt
    rcases Nat.lt_trichotomy (forward p i).length (forward p j).length with t|t|t
    · have h := Nat.mul_le_mul_right (m+1) t
      rw [Nat.succ_mul] at h
      omega
    · rw [t] at a;omega
    have h := Nat.mul_le_mul_right (m+1) t
    rw [Nat.succ_mul] at h
    omega
  have b := member p i
  rw [w] at b
  exact ⟨b.1.trans (member p j).2,(member p j).1.trans b.2⟩

end Rule30.Two.Column.Path.Region.Graph
