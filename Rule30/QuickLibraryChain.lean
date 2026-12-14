import Rule30.QuickLibraryBraidRelay

/-!
Localizing a carry. Suppose ray r flips every p ticks while the
first change for 2p is at s. The mask driving s cannot be identical
on two adjacent intervals of length p. At a differing phase the
value of that mask is exactly one earlier bit on r, possibly negated.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

def slot (p b m : Nat) := m*p+b

def near (x : Row) (s : Int) (t : Nat) := moving x t (s+1)

def mask (x : Row) (s : Int) (t : Nat) := near x s t || moving x t (s+2)

variable {x : Row} {r s : Int} {p : Nat}

theorem slot_succ (p b m : Nat) : slot p b (m+1)=p+slot p b m := by
  unfold slot
  rw [Nat.succ_mul]
  omega

theorem slot_pair (p b m : Nat) : slot p b (m+2)=2*p+slot p b m := by
  rw [slot_succ,slot_succ]
  omega

theorem slot_add (p b m d : Nat) : slot p (b+d) m=slot p b m+d := by
  unfold slot
  omega

theorem separated (h : Flip x p r) (g : Flip x (2*p) s) : s<r := by
  apply Int.lt_of_not_ge
  intro e
  apply g.1
  rcases (show r=s ∨ r<s by omega) with u|l
  · subst s
    rw [show 2*p=p+(p+0) by omega,h.inverts,h.inverts,moving_zero,Bool.not_not]
  have v := h.returns 0 2 s l
  rw [Nat.add_zero,moving_zero] at v
  exact v.symm

theorem source (h : Flip x p r) (b m : Nat) :
    moving x (slot p b (m+1)) r=(!moving x (slot p b m) r) := by
  rw [slot_succ,h.inverts]

theorem target (g : Flip x (2*p) s) (b m : Nat) :
    moving x (slot p b (m+2)) s=(!moving x (slot p b m) s) := by
  rw [slot_pair,g.inverts]

private theorem cancels (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem difference (g : Flip x (2*p) s) (b : Nat) :
    ∃ d<p, mask x s (b+d)≠mask x s (p+(b+d)) := by
  apply Classical.byContradiction
  intro no
  have same (d : Nat) (lt : d<p) : mask x s (b+d)=mask x s (p+(b+d)) :=
    Classical.byContradiction (fun h => no ⟨d,lt,h⟩)
  have invariant (d : Nat) (le : d≤p) :
      (moving x (b+d) s ^^ moving x (p+(b+d)) s)=(moving x b s ^^ moving x (p+b) s) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have step (t : Nat) : moving x (t+1) s=(moving x t s ^^ mask x s t) :=
        moving_step x t s
      rw [show b+(d+1)=b+d+1 by omega,show p+(b+d+1)=p+(b+d)+1 by omega,
        step,step,same _ le,cancels]
      exact ih (by omega)
  have e := invariant p (Nat.le_refl _)
  rw [show p+(b+p)=2*p+b by omega,Nat.add_comm b p,g.inverts] at e
  cases u : moving x b s <;> cases v : moving x (p+b) s <;> simp [u,v] at e

theorem repeated (g : Flip x (2*p) s) (b m : Nat) :
    mask x s (slot p b (m+2))=mask x s (slot p b m) ∧
    near x s (slot p b (m+2))=near x s (slot p b m) := by
  have h := (g.later (slot p b m)).2
  rw [slot_pair]
  unfold mask near
  rw [←h (s+1) (by omega),←h (s+2) (by omega)]
  exact ⟨rfl,rfl⟩

theorem alternate (g : Flip x (2*p) s) {u : Nat}
    (diff : mask x s u≠mask x s (p+u)) (m : Nat) :
    mask x s (slot p u (m+1))=(!mask x s (slot p u m)) := by
  induction m with
  | zero =>
    rw [slot_succ,show slot p u 0=u by simp [slot]]
    cases e : mask x s u <;> cases f : mask x s (p+u) <;> simp [e,f] at diff ⊢
  | succ m ih =>
    rw [(repeated g u m).1,ih,Bool.not_not]

private theorem even_odd {P : Nat → Prop} (a : P 0) (b : P 1)
    (step : ∀ m, P m → P (m+2)) (m : Nat) : P m := by
  have both : P m ∧ P (m+1) := by
    induction m with
    | zero => exact ⟨a,b⟩
    | succ m ih => exact ⟨ih.2,step m ih.1⟩
  exact both.1

theorem controlled (g : Flip x (2*p) s) {u : Nat}
    (diff : mask x s u≠mask x s (p+u)) :
    ∀ m, near x s (slot p u m)=(mask x s (slot p u m) &&
      (near x s u || near x s (p+u))) := by
  have zero (i : Nat) (h : mask x s i=false) : near x s i=false := (Bool.or_eq_false_iff.mp h).1
  intro m
  apply even_odd (m:=m)
  · rw [show slot p u 0=u by simp [slot]]
    cases a : mask x s u <;> cases b : mask x s (p+u)
    · exact False.elim (diff (a.trans b.symm))
    · exact zero _ a
    · rw [zero _ b,Bool.or_false,Bool.true_and]
    exact False.elim (diff (a.trans b.symm))
  · rw [show slot p u 1=p+u by simp [slot]]
    cases a : mask x s u <;> cases b : mask x s (p+u)
    · exact False.elim (diff (a.trans b.symm))
    · rw [zero _ a,Bool.false_or,Bool.true_and]
    · exact zero _ b
    exact False.elim (diff (a.trans b.symm))
  intro m ih
  rw [(repeated g u m).1,(repeated g u m).2]
  exact ih

end Rule30.Quick.Seven.Library.Chain
