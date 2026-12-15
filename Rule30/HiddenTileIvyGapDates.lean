import Rule30.HiddenTileIvyGapCycle

/-! Every report is caused by a generated one that survived
the entire preceding string of zero heads. The same time
formula handles a single response and an unlimited sequence. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Literal (Mounted)
open Fifo (line)
open Willow (older)
open Twig (Strike Raw)

variable {x : Row} {n k d j : Nat} {c b : Bool}

theorem prior (n k : Nat) : phase n (k+1)=last n ↔ phase n k=zeros n := by
  have e := bound n k
  by_cases u : phase n k=last n
  · rw [wrap u,u]
    unfold last
    omega
  rw [forward (by omega)]
  unfold last
  omega

theorem Loaded.dates (g : Loaded x n c b) (t : Nat) :
    riseAt (run x) 0 t ↔
      ∃q,t=anchor q+18 ∧ b=true ∧ phase n q=zeros n ∧ (c=true ∨ q=zeros n) := by
  simp only [g.reports,every,prior]
  simp only [last,Nat.succ.injEq]

theorem Loaded.first (g : Loaded x n c true) :
    riseAt (run x) 0 (anchor (zeros n)+18) ∧
      ∀t,t<anchor (zeros n)+18 → ¬riseAt (run x) 0 t := by
  refine ⟨(g.dates _).mpr ⟨zeros n,rfl,rfl,Nat.mod_eq_of_lt (by unfold span last;omega),
    Or.inr rfl⟩,?_⟩
  intro t l e
  obtain ⟨q,z,_,a,_⟩ := (g.dates t).mp e
  have u : phase n q≤q := Nat.mod_le _ _
  unfold anchor period at *
  omega

theorem Loaded.dark (g : Loaded x n c false) (t : Nat) : ¬riseAt (run x) 0 t := by
  simp [g.dates]

theorem Loaded.once (g : Loaded x n false true) (t : Nat) :
    riseAt (run x) 0 t ↔ t=anchor (zeros n)+18 := by
  constructor
  · intro h
    obtain ⟨q,z,_,_,e⟩ := (g.dates t).mp h
    rcases e with e|rfl
    · contradiction
    exact z
  rintro rfl
  exact g.first.1

theorem place (n m u : Nat) (l : u<span n) : phase n (span n*m+u)=u := by
  unfold phase
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem Loaded.repeated (g : Loaded x n true true) (t : Nat) :
    riseAt (run x) 0 t ↔ ∃m,t=anchor (span n*m+zeros n)+18 := by
  rw [g.dates]
  constructor
  · rintro ⟨q,rfl,_,e,_⟩
    refine ⟨q/span n,?_⟩
    have z := Nat.div_add_mod q (span n)
    change q%span n=zeros n at e
    rw [e] at z
    rw [z]
  rintro ⟨m,rfl⟩
  exact ⟨_,rfl,rfl,place n m _ (by unfold span last;omega),Or.inl rfl⟩

theorem Loaded.censored (g : Loaded x n c b) (a : occupied x k)
    (v : Strike d j) (t : Nat) :
    riseAt (veto x k d j) 0 t ↔ riseAt (run x) 0 t ∧ t+period<anchor k+18 := by
  rw [g.filtered a v,g.reports]
  constructor
  · rintro ⟨q,h,l,e⟩
    exact ⟨⟨_,h,e⟩,by unfold anchor period at *;omega⟩
  rintro ⟨⟨q,h,e⟩,l⟩
  exact ⟨_,h,by unfold anchor period at *;omega,e⟩

end Rule30.HiddenTile.Ivy.Gap
