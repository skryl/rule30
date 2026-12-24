import Rule30.CouplerStripeSelectBankVoteFlowTick

/-! A permanently low guard at a stationary physical site
would freeze every column to its west, which contradicts the
advancing western edge of the finite patch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Edge (x : Row) (m : Int) := x m=true ∧ ∀i : Int,i<m → x i=false

def Still (x : Row) (i : Int) (t : Nat) :=
  ∀u : Nat,t≤u → Rule30.run x (u+1) i=Rule30.run x u i

variable {x : Row} {m i : Int} {t : Nat}

theorem edge (h : Edge x m) (t : Nat) : Edge (Rule30.run x t) (m-↑t) := by
  induction t with
  | zero => simpa [Rule30.run] using h
  | succ t ih =>
    obtain ⟨a,b⟩ := ih
    constructor
    · rw [Rule30.run,Rule30.step,show m-↑(t+1:Nat)+1=m-↑t by omega,a,
        b _ (by omega),b _ (by omega)]
      rfl
    intro j l
    rw [Rule30.run,Rule30.step,b _ (by omega),b _ (by omega),b _ (by omega)]
    rfl

theorem forcedWest (h : Still x i t) (g : Still x (i+1) t) : Still x (i-1) t := by
  intro u l
  have y := h (u+1) (by omega)
  rw [h u l] at y
  have z := h u l
  rw [Rule30.run,Rule30.step] at z
  rw [Rule30.run,Rule30.step,h u l,g u l] at y
  exact (show ∀a b c d : Bool,Rule30.localRule a b c=b → Rule30.localRule d b c=b → a=d
    by decide) _ _ _ _ y z

theorem farther (h : Still x i t) (g : Still x (i+1) t) (d : Nat) :
    Still x (i-↑d) t ∧ Still x (i-↑d+1) t := by
  induction d with
  | zero => simpa using And.intro h g
  | succ d ih =>
    rw [show i-↑(d+1:Nat)=i-↑d-1 by omega,Int.sub_add_cancel]
    exact ⟨forcedWest ih.1 ih.2,ih.1⟩

theorem impossible (e : Edge x m) (h : Still x i t) (g : Still x (i+1) t) : False := by
  let u := t+(m-i).toNat
  let d := (i-(m-↑u-1)).toNat
  have a := (farther h g d).1 u (by unfold u;omega)
  obtain ⟨b,c⟩ := edge e u
  have y := (edge e (u+1)).1
  have v : i-↑d=m-↑(u+1:Nat) := by unfold d u;omega
  rw [v,y,c _ (by omega)] at a
  contradiction

theorem guardRises (e : Edge x m) (i : Int) (t : Nat) :
    ∃u : Nat,t≤u ∧ Rule30.run x u i=true := by
  by_cases b : ∃u : Nat,t≤u ∧ Rule30.run x u i=true
  · exact b
  have z (u : Nat) (l : t≤u) : Rule30.run x u i=false := by
    cases c : Rule30.run x u i with
    | false => rfl
    | true => exact False.elim (b ⟨u,l,c⟩)
  have f (r : Nat) (l : t≤r) : Still x i r :=
    fun u q => (z (u+1) (by omega)).trans (z u (by omega)).symm
  exfalso
  by_cases a : ∃u : Nat,t≤u ∧ Rule30.run x u (i+1)=true
  · obtain ⟨u,l,y⟩ := a
    have high (d : Nat) : Rule30.run x (u+d) (i+1)=true := by
      induction d with
      | zero => exact y
      | succ d ih =>
        rw [←Nat.add_assoc,Rule30.run,Rule30.step,Int.add_sub_cancel,z _ (by omega),ih]
        rfl
    apply impossible e (f u l)
    intro v g
    have m := high (v-u)
    have r := high (v-u+1)
    rw [show u+(v-u)=v by omega] at m
    rw [show u+(v-u+1)=v+1 by omega] at r
    exact r.trans m.symm
  apply impossible e (f t (Nat.le_refl _))
  have low (u : Nat) (l : t≤u) : Rule30.run x u (i+1)=false := by
    cases c : Rule30.run x u (i+1) with
    | false => rfl
    | true => exact False.elim (a ⟨u,l,c⟩)
  intro u l
  rw [low _ (by omega),low _ l]

end Rule30.WriteChain.Select.Bank.Vote.Flow
