import Rule30.BobbinLanesAlarm

/-!
A single instruction always suffices to preserve a positive alarm
at its exact tick when the initial packet is fixed. If each
instruction reads at most one input cell this gives a disjunction
of literals, even with repetition, negation and infinite programs.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {x : Row} {p : Program} {n : Nat} {i : Value}

theorem decisive (g : Station.Ready x p n i) {t : Nat} (h : detector.fires (run x t)) :
    ∃ j, n≤j ∧ j≤n+t/period ∧
      ∀ ⦃z q⦄,Station.Ready z q n i → q j=p j → detector.fires (run z t) := by
  obtain ⟨k,e,a⟩ := (atTick g _).mp h
  rcases a with d|d|⟨v,u,l,s⟩
  · exact ⟨n,Nat.le_refl _,Nat.le_add_right _ _,fun _ _ r _ => (atTick r _).mpr ⟨_,e,.inl d⟩⟩
  · exact ⟨n,Nat.le_refl _,Nat.le_add_right _ _,fun _ _ r _ => (atTick r _).mpr ⟨_,e,.inr (.inl d)⟩⟩
  refine ⟨n+u,by omega,by unfold anchor period at *;omega,?_⟩
  intro z q r d
  apply (atTick r _).mpr
  exact ⟨_,e,.inr (.inr ⟨v,u,l,by rw [Hit,d];exact s⟩)⟩

theorem enough (g : Station.Ready x p n i) (h : detector.eventually x) :
    ∃ j, ∀ ⦃z q⦄,Station.Ready z q n i → q j=p j → detector.eventually z := by
  obtain ⟨t,d⟩ := h
  obtain ⟨j,_,_,s⟩ := decisive g d
  exact ⟨j,fun _ _ r e => ⟨t,s r e⟩⟩

theorem rectangle {y z : Row} {q r : Program}
    (g : Station.Ready x p n i) (f : Station.Ready y q n i) (d : Station.Ready z r n i)
    (u : ∀ j,q j=p j ∨ r j=p j) (h : detector.eventually x) :
    detector.eventually y ∨ detector.eventually z := by
  obtain ⟨j,s⟩ := enough g h
  exact (u j).imp (s f) (s d)

variable {α : Type} {board : (α → Bool) → Row} {program : (α → Bool) → Program}

def Unary (m : (α → Bool) → Program) :=
  ∀ j,(∀ v w,m v j=m w j) ∨ ∃ a : α,∀ v w,v a=w a → m v j=m w j

def Literal (f : (α → Bool) → Prop) (w : α → Bool) :=
  (∀ v,f v) ∨ ∃ a : α,∀ v,v a=w a → f v

theorem cube (g : ∀ w,Station.Ready (board w) (program w) n i)
    (u : Unary program) (w : α → Bool) :
    detector.eventually (board w) ↔ Literal (fun v => detector.eventually (board v)) w := by
  constructor
  · intro h
    obtain ⟨j,s⟩ := enough (g w) h
    rcases u j with a|⟨a,b⟩
    · exact .inl (fun v => s (g v) (a v w))
    exact .inr ⟨a,fun v e => s (g v) (b v w e)⟩
  rintro (h|⟨a,h⟩)
  · exact h w
  exact h w rfl

theorem sole (g : ∀ w,Station.Ready (board w) (program w) n i)
    (u : Unary program) {w v y : α → Bool} {a b : α}
    (h : detector.eventually (board w))
    (m : ∀ j,j≠a → v j=w j) (s : ¬detector.eventually (board v))
    (l : ∀ j,j≠b → y j=w j) (r : ¬detector.eventually (board y)) : a=b := by
  rcases (cube g u w).mp h with f|⟨j,f⟩
  · exact False.elim (s (f v))
  have d : j=a := Classical.byContradiction fun q => s (f v (m j q))
  have e : j=b := Classical.byContradiction fun q => r (f y (l j q))
  exact d.symm.trans e

end Rule30.ForwardLoom.Bobbin.Lanes
