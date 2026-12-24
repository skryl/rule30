import Rule30.CouplerStripeSelectBankVoteFlowSwitch

/-! One fresh input per choice suffices for an arbitrary
finite immediate-versus-wait word. Packing starts on the initial
row. Nothing intervenes on the running trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (Shared)

def Patch (y x : Row) (i : Int) (n : Nat) :=
  ∀r : Int,r≤site i n ∨ i<r → y r=x r

def Fits (x : Row) (j i : Int) (t n : Nat) (w : Nat → Bool) :=
  ∀u : Nat,u<n → (pause x j i t (u+1)=0 ↔ w u=true)

variable {x y : Row} {i j : Int} {t n : Nat} {w : Nat → Bool}

theorem outside (p : Patch y x i n) : Shared (i+1) y x :=
  fun r e => p r (Or.inr (by omega))

theorem grow (p : Patch y x i n) : Patch y x i (n+1) := by
  intro r u
  exact p r (by unfold site at *;omega)

theorem switch (p : Patch y x i n) : Patch (change y (site i n)) x i (n+1) := by
  intro r u
  rw [change,if_neg (by unfold site at u ⊢;omega)]
  exact grow p _ u

theorem extend (h : Beacon y j) (l : i+1<j) (g : Fits y j i t n w) :
    ∃z,(z=y ∨ z=change y (site i n)) ∧ Fits z j i t (n+1) w := by
  by_cases b : pause y j i t (n+1)=0 ↔ w n=true
  · refine ⟨y,Or.inl rfl,?_⟩
    intro u e
    by_cases v : u=n
    · rw [v];exact b
    exact g u (by omega)
  refine ⟨change y (site i n),Or.inr rfl,?_⟩
  intro u e
  by_cases v : u=n
  · rw [v,opposite h l (eastern y (site i n)) (oppositeAt y (site i n))]
    rcases Decidable.em (pause y j i t (n+1)=0) with k|k
    · exact iff_of_false (fun z => z k) (fun z => b (iff_of_true k z))
    exact iff_of_true k (Classical.byContradiction fun z => b (iff_of_false k z))
  rw [equalPause (eastern y (site i n)) _ _ _ (by unfold site;omega)]
  exact g u (by omega)

theorem program (h : Beacon x j) (l : i+1<j) (t n : Nat) (w : Nat → Bool) :
    ∃y,Patch y x i n ∧ Fits y j i t n w := by
  induction n with
  | zero => exact ⟨x,fun _ _ => rfl,fun _ u => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨y,p,g⟩ := ih
    obtain ⟨z,u,f⟩ := extend (inherits h (outside p) (by omega)) l g
    refine ⟨z,?_,f⟩
    rcases u with rfl|rfl
    · exact grow p
    exact switch p

end Rule30.WriteChain.Select.Bank.Vote.Flow
