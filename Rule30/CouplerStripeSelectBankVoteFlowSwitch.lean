import Rule30.CouplerStripeSelectBankVoteFlowEast

/-! A single different initial cell forces the opposite
control decision. All earlier transfer dates are preserved. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

variable {x y : Row} {i j : Int} {t n : Nat}

theorem flipOutput (s : Shared (site i n+1) y x) (e : y (site i n)=(!x (site i n)))
    (j : Int) (t : Nat) : output y j i t n=(!output x j i t n) := by
  have z := Switch.Register.flip s (date x j i t n)
  rw [e] at z
  rw [output,output,equalDate s _ _ _ (by omega)]
  exact (show ∀a b c : Bool,(a ^^ b)=(!c ^^ c) → a=(!b) by decide) _ _ _ z

theorem opposite (h : Beacon x j) (l : i+1<j)
    (s : Shared (site i n+1) y x) (e : y (site i n)=(!x (site i n))) (t : Nat) :
    pause y j i t (n+1)=0 ↔ pause x j i t (n+1)≠0 := by
  have f := inherits h s (by unfold site;omega)
  rw [choice f l,flipOutput s e,equalPhase s _ _ _ (Int.le_refl _),Ne,choice h l]
  exact (show ∀a b : Bool,(!a)=b ↔ ¬a=b by decide) _ _

def change (x : Row) (u : Int) : Row :=
  fun a => if a=u then !x a else x a

theorem eastern (x : Row) (u : Int) : Shared (u+1) (change x u) x := by
  intro v l
  rw [change,if_neg (by omega)]

theorem oppositeAt (x : Row) (u : Int) : change x u u=(!x u) := by
  rw [change,if_pos rfl]

theorem alternate (h : Beacon x j) (l : i+1<j) (t n : Nat) :
    let y := change x (site i n)
    (∀v : Nat,v≤n+1 → date y j i t v=date x j i t v) ∧
    (∀v : Nat,v<n → output y j i t v=output x j i t v) ∧
    output y j i t n=(!output x j i t n) ∧
    (pause y j i t (n+1)=0 ↔ pause x j i t (n+1)≠0) := by
  have s := eastern x (site i n)
  have e := oppositeAt x (site i n)
  exact ⟨fun v u => equalDate s j t v (by unfold site;omega),
    fun v u => equalOutput s j t v (by unfold site;omega),flipOutput s e _ _,opposite h l s e t⟩

end Rule30.WriteChain.Select.Bank.Vote.Flow
