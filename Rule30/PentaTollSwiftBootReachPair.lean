import Rule30.PentaTollSwiftBootReach

/-! In a 010 triple, letting the last site be i, every eastern
completion gives the same prefix through i after two steps.
The intervening step may vary at i. Pairing ticks and restricting
this shortcut to i above the receiver preserves every contact. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Reach
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def clear (x : Row) (i : Int) :=
  decide (220<i) && !(x (i-2)) && x (i-1) && !(x i)

def pair (x : Row) (i : Int) := if clear x i then i else edge x 2 i

def quick (x : Row) : Nat → Int → Int
  | 0,i => i
  | 1,i => edge x 1 i
  | t+2,i => quick x t (pair (run x t) i)

variable {x y : Row} {i j : Int} {t : Nat}

theorem leveled (h : clear x i=true) :
    220<i ∧ step x (i-1)=true ∧ step (step x) i=false := by
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨l,a⟩,b⟩,c⟩ := h
  refine ⟨l,?_,?_⟩
  · rw [step,show i-1-1=i-2 by omega,show i-1+1=i by omega,a,b,c]
    rfl
  simp only [step,show i-1-1=i-2 by omega,show i-1+1=i by omega,
    show i+1-1=i by omega,a,b,c,localRule]
  cases x (i+1) <;> rfl

theorem ceiling (x : Row) (i : Int) : i≤pair x i ∧ pair x i≤edge x 2 i := by
  have := (bounds x 2 i).1
  unfold pair
  split <;> omega

theorem two (l : 220≤i) (h : ∀j,j≤pair x i → x j=y j) :
    pair x i=pair y i ∧ (∀j,j≤220 → run x 1 j=run y 1 j) ∧
      ∀j,j≤i → run x 2 j=run y 2 j := by
  have := (ceiling x i).1
  have c : clear x i=clear y i := by
    rw [clear,clear,h (i-2) (by omega),h (i-1) (by omega),h i (by omega)]
  by_cases f : clear x i=true
  · have g := f
    rw [c] at g
    obtain ⟨e,u,v⟩ := leveled f
    obtain ⟨_,a,b⟩ := leveled g
    have p (j : Int) (r : j<i) : step x j=step y j := by
      rw [step,step,h _ (by omega),h _ (by omega),h _ (by omega)]
    have twice (w : Row) (k : Int) :
        step (step w) k=localRule (step w (k-1)) (step w k) (step w (k+1)) := rfl
    refine ⟨by rw [pair,pair,if_pos f,if_pos g],fun j r=>p j (by omega),?_⟩
    intro j r
    by_cases q : j=i
    · subst j;exact v.trans b.symm
    by_cases d : j=i-1
    · subst j
      change step (step x) (i-1)=step (step y) (i-1)
      rw [twice,twice,u,a,p _ (by omega),localRule,localRule,Bool.true_or,Bool.true_or]
    change step (step x) j=step (step y) j
    rw [twice,twice,p _ (by omega),p _ (by omega),p _ (by omega)]
  rw [pair,if_neg f] at h
  obtain ⟨e,r⟩ := shield h
  exact ⟨by rw [pair,pair,←c,if_neg f,if_neg f,e],fun j a=>earlier h (by decide) (by omega),r⟩

theorem compose (x : Row) (t : Nat) (i : Int) :
    edge x (t+2) i=edge x t (edge (run x t) 2 i) := by
  simp only [edge,run_add,run]

theorem tight (x : Row) (t : Nat) (i : Int) : i≤quick x t i ∧ quick x t i≤edge x t i := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    match t with
    | 0 => simp [quick,edge]
    | 1 => rw [quick];exact ⟨(bounds x 1 i).1,Int.le_refl _⟩
    | t+2 =>
      rw [quick,compose]
      obtain ⟨a,b⟩ := ih t (by omega) (pair (run x t) i)
      obtain ⟨s,u⟩ := ceiling (run x t) i
      exact ⟨Int.le_trans s a,Int.le_trans b (right _ _ u)⟩

theorem screens (l : 220≤i) (h : ∀j,j≤quick x t i → x j=y j) :
    quick x t i=quick y t i ∧ (∀j,j≤i → run x t j=run y t j) ∧
      ∀s,s≤t → ∀j,j≤220 → run x s j=run y s j := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    match t with
    | 0 =>
      refine ⟨rfl,h,?_⟩
      intro s k j a
      rw [show s=0 by omega]
      exact h _ (by rw [quick];omega)
    | 1 =>
      rw [quick] at h
      obtain ⟨e,r⟩ := shield h
      exact ⟨e,r,fun s k j a=>earlier h k (by omega)⟩
    | t+2 =>
      rw [quick] at h
      have u := (ceiling (run x t) i).1
      obtain ⟨e,r,v⟩ := ih t (by omega) (by omega) h
      obtain ⟨a,b,c⟩ := two l r
      refine ⟨by rw [quick,quick,←a,e],?_,?_⟩
      · rw [run_add,run_add];exact c
      intro s k j z
      by_cases d : s≤t
      · exact v s d j z
      by_cases f : s=t+1
      · rw [f,run_add,run_add];exact b j z
      rw [show s=t+2 by omega,run_add,run_add]
      exact c j (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Reach
