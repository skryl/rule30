import Rule30.CouplerStripeFlowMergeColumn

/-! A low column and a high eastern beacon force an alternating
half-line. After the first high on its east, even the waiting time
for this half-line to form is zero. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Solid (x : Row) (a : Int) (t : Nat) := ∀u : Nat,t≤u → Rule30.run x u a=true

def Stripe (x z : Row) (a : Int) (t : Nat) :=
  ∀u : Nat,t≤u → ∀v : Int,v≤a → Rule30.run x u v=z v

def phaseRow (a : Int) : Row := fun v => decide ((v-a)%2=1)

variable {x z : Row} {a j : Int} {t u : Nat}

theorem phaseSpec (a : Int) : Alt (phaseRow a) ∧ phaseRow a a=false := by
  constructor
  · intro v
    apply Bool.eq_iff_iff.mpr
    simp only [phaseRow,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  simp [phaseRow]

theorem darkMore (p : Dark x a t) (q : Dark x (a+1) t) :
    Dark x (a+2) t := by
  intro u l
  have e := q (u+1) (by omega)
  rw [Rule30.run,Rule30.step,Rule30.localRule,Int.add_sub_cancel,
    show a+1+1=a+2 by omega,p u l,q u l] at e
  simpa using e

theorem darkAll (p : Dark x a t) (q : Dark x (a+1) t) (n : Nat) :
    Dark x (a+↑n) t ∧ Dark x (a+↑n+1) t := by
  induction n with
  | zero => simpa using And.intro p q
  | succ n ih =>
    rw [show a+↑(n+1:Nat)=a+↑n+1 by omega,show a+↑n+1+1=a+↑n+2 by omega]
    exact ⟨ih.2,darkMore ih.1 ih.2⟩

theorem latch (p : Dark x a t) (l : t≤u) (h : Rule30.run x u (a+1)=true) :
    Solid x (a+1) u := by
  intro w e
  induction w with
  | zero => rwa [show 0=u by omega]
  | succ w ih =>
    by_cases f : u=w+1
    · rwa [←f]
    rw [Rule30.run,Rule30.step,Rule30.localRule,Int.add_sub_cancel,p w (by omega),
      ih (by omega)]
    rfl

theorem light (p : Dark x a t) (b : Beacon x j) (e : a≤j+↑t) :
    ∃u,t≤u ∧ Solid x (a+1) u := by
  by_cases f : ∃u : Nat,t≤u ∧ Rule30.run x u (a+1)=true
  · obtain ⟨u,l,h⟩ := f
    exact ⟨u,l,latch p l h⟩
  have q : Dark x (a+1) t := by
    intro u l
    cases h : Rule30.run x u (a+1) with
    | false => rfl
    | true => exact False.elim (f ⟨u,l,h⟩)
  have k := (darkAll p q (j+↑t-a).toNat).1 t (Nat.le_refl _)
  have g := b t
  rw [right] at g
  rw [show a+↑(j+↑t-a).toNat=j+↑t by omega,g] at k
  contradiction

theorem behind (h : Alt z) (p : ∀u : Nat,t≤u → Rule30.run x u a=z a)
    (q : ∀u : Nat,t≤u → Rule30.run x u (a+1)=z (a+1)) (n : Nat) :
    ∀u : Nat,t≤u → Rule30.run x u (a-↑n)=z (a-↑n) ∧
      Rule30.run x u (a-↑n+1)=z (a-↑n+1) := by
  induction n with
  | zero => intro u l;simpa using And.intro (p u l) (q u l)
  | succ n ih =>
    intro u l
    obtain ⟨v,w⟩ := ih u l
    have d := (ih (u+1) (by omega)).1
    rw [Rule30.run,Rule30.step,Rule30.localRule,v,w,h (a-↑n)] at d
    rw [show a-↑(n+1:Nat)=a-↑n-1 by omega,Int.sub_add_cancel,h.left]
    exact ⟨(show ∀r s : Bool,(r ^^ (s || !s))=s → r=(!s) by decide) _ _ d,v⟩

theorem steady (p : Dark x a t) (q : Solid x (a+1) u) (l : t≤u)
    (h : Alt z) (e : z a=false) : Stripe x z (a+1) u := by
  have k : z (a+1)=true := by rw [h _,e];rfl
  intro v d i f
  by_cases b : i=a+1
  · rw [b,k,q _ d]
  have r := (behind (a:=a) (t:=u) h (fun w g => (p w (by omega)).trans e.symm)
    (fun w g => (q w g).trans k.symm) (a-i).toNat v d).1
  rwa [show a-↑(a-i).toNat=i by omega] at r

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
