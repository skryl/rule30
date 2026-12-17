import Rule30.PentaTollSwiftBootSparseCone

/-! A right edge for a prefix observation that adapts to its
actual orbit. At a high center the right neighbor cannot affect
the next state. A low center moves the required edge one site
east. A single backward pass therefore gives a safe input bound. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Reach
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def edge (x : Row) : Nat → Int → Int
  | 0,i => i
  | t+1,i => edge x t (if run x t i then i else i+1)

variable {x y : Row} {t n : Nat} {i j : Int}

theorem bounds (x : Row) (t : Nat) (i : Int) : i≤edge x t i ∧ edge x t i≤i+↑t := by
  induction t generalizing i with
  | zero => simp [edge]
  | succ t ih =>
    rw [edge]
    split
    · have := ih i;omega
    · have := ih (i+1);omega

theorem right (x : Row) (t : Nat) (l : i≤j) : edge x t i≤edge x t j := by
  induction t generalizing i j with
  | zero => exact l
  | succ t ih =>
    by_cases e : i=j
    · rw [e];exact Int.le_refl _
    rw [edge,edge]
    apply ih
    split <;> split <;> omega

theorem later (x : Row) (i : Int) (l : t≤n) : edge x t i≤edge x n i := by
  induction n with
  | zero => rw [show t=0 by omega];exact Int.le_refl _
  | succ n ih =>
    by_cases e : t=n+1
    · rw [e];exact Int.le_refl _
    apply Int.le_trans (ih (by omega))
    rw [edge]
    exact right x n (by split <;> omega)

theorem shield (h : ∀j,j≤edge x t i → x j=y j) :
    edge x t i=edge y t i ∧ ∀j,j≤i → run x t j=run y t j := by
  induction t generalizing i with
  | zero => exact ⟨rfl,h⟩
  | succ t ih =>
    rw [edge] at h
    obtain ⟨r,f⟩ := ih h
    have g := f i (by split <;> omega)
    refine ⟨by rw [edge,edge,←g,r],?_⟩
    intro j l
    have c := f (j-1) (by split <;> omega)
    have d := f j (by split <;> omega)
    rw [run,run,step,step,c,d]
    by_cases e : j=i ∧ run x t i=true
    · obtain ⟨rfl,z⟩ := e
      rw [←d,z,localRule,localRule,Bool.true_or,Bool.true_or]
    have r : j+1≤(if run x t i then i else i+1) := by
      split
      · rename_i high
        have m : j≠i := fun a=>e ⟨a,high⟩
        omega
      omega
    rw [f (j+1) r]

theorem earlier (h : ∀j,j≤edge x n i → x j=y j) (a : t≤n) (l : j≤i) :
    run x t j=run y t j :=
  (shield (t:=t) (i:=i) (fun k b=>h k (Int.le_trans b (later _ _ a)))).2 j l

end Rule30.Penta.Toll.Swift.Hold.Boot.Reach
