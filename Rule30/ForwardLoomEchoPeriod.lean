import Rule30.ForwardLoomEchoGap

/-! No adjacent pair can settle to any temporal period.
At least one of the two individual sites fails every eventual period. -/
namespace Rule30.ForwardLoom.Echo
open Rotor.Front.Pair.Compass.Queue.Flare

def settles (x : Row) (i : Int) :=
  ∃ t p : Nat, 0<p ∧ ∀ u≥t, run x (u+p) i=run x u i

def settlesPair (x : Row) (i : Int) :=
  ∃ t p : Nat, 0<p ∧ ∀ u≥t, reading x i (u+p)=reading x i u

variable {x : Row} {i : Int} {t p n : Nat}

private theorem mult (a : ∀ u≥t, run x (u+p) i=run x u i) (k : Nat) :
    ∀ u≥t, run x (u+p*k) i=run x u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro u h
    rw [Nat.mul_succ,←Nat.add_assoc,a _ (by omega),ih _ h]

theorem both : settlesPair x i ↔ settles x i ∧ settles x (i+1) := by
  constructor
  · rintro ⟨t,p,g,r⟩
    exact ⟨⟨t,p,g,fun u h => congrArg Prod.fst (r u h)⟩,
      ⟨t,p,g,fun u h => congrArg Prod.snd (r u h)⟩⟩
  rintro ⟨⟨t,p,g,r⟩,⟨u,q,h,s⟩⟩
  refine ⟨max t u,p*q,Nat.mul_pos g h,fun v b => Prod.ext (mult r q v (by omega)) ?_⟩
  rw [Nat.mul_comm p q]
  exact mult s p v (by omega)

theorem never (h : Armed x (site n)) (r : rings x) (i : Int) :
    ¬settlesPair x i := by
  rintro ⟨t,p,g,f⟩
  obtain ⟨k,w⟩ := separate h r i (by omega : t<t+p)
  rw [show t+p+k=t+k+p by omega,f _ (by omega)] at w
  exact w rfl

theorem single (h : Armed x (site n)) (r : rings x) (i : Int) :
    ¬settles x i ∨ ¬settles x (i+1) := by
  by_cases a : settles x i
  · exact Or.inr (fun b => never h r i (both.mpr ⟨a,b⟩))
  exact Or.inl a

theorem criterion (h : Armed x (site n)) (a : i+1<site n) :
    ¬settlesPair x i ↔ rings x := by
  refine ⟨?_,fun r => never h r i⟩
  intro f
  exact Classical.byContradiction (fun r => f ⟨0,11,by decide,fun u _ =>
    Prod.ext (periodic h r i (by omega) u) (periodic h r (i+1) a u)⟩)

end Rule30.ForwardLoom.Echo
