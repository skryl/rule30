import Rule30.DoubleRelayBobbinTrackLatchEdgeBudgetState

/-! Charge each spurious match to an erased pulse in the open
interval between its endpoints. A genuine match instead pays either
one count increment or one missing endpoint in the closed interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
set_option Elab.async false

def spent : List Nat → Nat → Nat
  | [],_ => 0
  | i::xs,n => spent xs n + if i<n then 1 else 0

variable {xs : List Nat} {a b i k start : Nat} {lit : Bool}
    {f : Nat → Prop} {g : Nat → Bool}

theorem spent_le (xs : List Nat) (a : Nat) : spent xs a≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => rw [spent,List.length_cons];split <;> omega

theorem spent_mono (xs : List Nat) (l : a≤b) : spent xs a≤spent xs b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => rw [spent,spent];split <;> split <;> omega

theorem spent_strict (m : i∈xs) (l : a≤i) (u : i<b) : spent xs a<spent xs b := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    rw [spent,spent]
    rcases List.mem_cons.mp m with rfl|r
    · have := spent_mono xs (Nat.le_trans l (Nat.le_of_lt u))
      rw [if_neg (by omega),if_pos u]
      omega
    have := ih r
    split <;> split <;> omega

/-- The list is an upper bound on all failures after cold start.
It may include unused dates or repeat dates. -/
structure Feed (f : Nat → Prop) (g : Nat → Bool) (start : Nat) (xs : List Nat) : Prop where
  actual : ∀t,heard g t → start≤t ∧ f t
  cover : ∀t,start≤t → f t → ¬heard g t → t∈xs

theorem Feed.missing (p : Feed f g start xs) (no : ¬Duo.pair lit f)
    (e : Match lit (heard g) a b) :
    ∃t,a<t ∧ t<b ∧ t∈xs := by
  obtain ⟨⟨x,l,y,w⟩,r⟩ := e
  have m := p.actual a x
  have n := p.actual b y
  apply Classical.byContradiction
  intro z
  apply no
  refine ⟨a,b,⟨m.2,l,n.2,?_⟩,r⟩
  intro t u v q
  exact z ⟨t,u,v,p.cover t (by omega) q (w _ u v)⟩

theorem Feed.false_count (p : Feed f g start xs) (no : ¬Duo.pair lit f)
    (k b : Nat) : score lit k g b≤spent xs b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    cases b with
    | zero => exact Nat.zero_le _
    | succ b =>
      rw [advance]
      split
      · rename_i y
        obtain ⟨a,gap⟩ := (exact lit k g b).mp y
        obtain ⟨t,u,v,z⟩ := p.missing no gap
        have old := ih (a+1) (by omega)
        have save := spent_strict (a:=a+1) (b:=b+1) z (by omega) (by omega)
        rw [quiet lit k g (show a+1≤b by omega) gap.1.2.2.2]
        omega
      exact Nat.le_trans (ih b (by omega)) (spent_mono _ (by omega))

theorem Feed.sound (p : Feed f g start xs) (budget : xs.length≤k)
    (h : alarm lit k g b=true) : Duo.pair lit f := by
  apply Classical.byContradiction
  intro no
  rw [alarm,decide_eq_true_eq] at h
  have := p.false_count no k b
  have := spent_le xs b
  omega

theorem Feed.transfer (p : Feed f g start xs) (s : start≤a)
    (r : Match lit f a b) :
    Match lit (heard g) a b ∨ ∃t,a≤t ∧ t≤b ∧ t∈xs := by
  obtain ⟨⟨x,l,y,w⟩,u⟩ := r
  by_cases a₁ : heard g a
  · by_cases b₁ : heard g b
    · exact .inl ⟨⟨a₁,l,b₁,fun i d e z => w i d e (p.actual i z).2⟩,u⟩
    exact .inr ⟨b,by omega,by omega,p.cover b (by omega) y b₁⟩
  exact .inr ⟨a,by omega,by omega,p.cover a s x a₁⟩

theorem Feed.charge (p : Feed f g start xs) (s : start≤a) (r : Match lit f a b)
    (k : Nat) :
    score lit k g (b+1)=k+1 ∨
      score lit k g a+spent xs a < score lit k g (b+1)+spent xs (b+1) := by
  have l := r.1.2.1
  have u := mono lit k g (Nat.le_of_lt l)
  have v := spent_mono xs (show a≤b+1 by omega)
  rcases p.transfer s r with m|⟨t,h,y,z⟩
  · rw [advance,if_pos ((exact lit k g b).mpr ⟨a,m⟩)]
    omega
  have := spent_strict z h (show t<b+1 by omega)
  have := mono lit k g (show b≤b+1 by omega)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Budget
