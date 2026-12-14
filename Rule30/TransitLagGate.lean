import Rule30.TransitLagClock

/-!
A full mixed derivative of one supplies a two-variable AND up to
input and output polarity at every chosen pair of addresses. The
arguments concern logical bits on valid phases.
-/
namespace Rule30.Transit.Lag
open Arithmetic (Tape)
open Controlled.Exact (delta)

variable {f : Controlled.Test} {a b n : Nat} {x : Tape}

private theorem commute (a b : Nat) (f : Controlled.Test) :
    delta a (delta b f)=delta b (delta a f) := by
  have eq (z : Tape) : Integrals.flip (Integrals.flip z a) b =
      Integrals.flip (Integrals.flip z b) a := by
    funext i
    by_cases l : i=a <;> by_cases r : i=b <;> simp only [Integrals.flip,l,r] <;>
      simp_all
  funext y
  unfold delta
  rw [eq]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))
    by decide) _ _ _ _

private theorem witness (h : delta a f x=true) : ∃ y, f y=true := by
  by_cases e : f x=true
  · exact ⟨x,e⟩
  exact ⟨Integrals.flip x a,by simpa [delta,e] using h⟩

theorem essential (h : full n f x=true) (lt : a<n) : ∃ y, delta a f y=true := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [full] at h
    by_cases e : a=n
    · subst a
      suffices ∀ (m : Nat) (g : Controlled.Test), full m g x=true → ∃ y, g y=true from
        this _ _ h
      intro m
      induction m with
      | zero => exact fun _ e => ⟨x,e⟩
      | succ m im =>
        intro g h
        rw [full] at h
        obtain ⟨_,w⟩ := im _ h
        exact witness w
    obtain ⟨y,q⟩ := ih h (by omega)
    rw [commute] at q
    exact witness q

theorem nonlinear (h : full n f x=true) (lt : a<b) (hi : b<n) :
    ∃ y, delta a (delta b f) y=true := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [full] at h
    by_cases e : b=n
    · subst b;exact essential h lt
    obtain ⟨y,q⟩ := ih h (by omega)
    rw [commute b n,commute a n] at q
    exact witness q

def branch (x : Tape) (a b : Nat) (u v : Bool) : Tape :=
  fun i => if i=a then u else if i=b then v else x i

/-- With fixed auxiliary bits, the truth table has one exceptional
entry. The signs depend on the table and chosen addresses. -/
def Polar (f : Controlled.Test) (x : Tape) (a b : Nat) (l r z : Bool) :=
  ∀ u v, f (branch x a b u v) = (z ^^ ((u ^^ l) && (v ^^ r)))

private def table (a b c d l r : Bool) :=
  if l then if r then d else c else if r then b else a

private theorem truth : ∀ a b c d i j : Bool,
    let f := table a b c d
    ((f i j ^^ f i (!j)) ^^ (f (!i) j ^^ f (!i) (!j)))=true →
      ∀ s t,
        let l := a ^^ b
        let r := a ^^ c
        f s t = ((a ^^ (l && r)) ^^ ((s ^^ l) && (t ^^ r))) := by decide

theorem gate (h : full n f x=true) (lt : a<b) (hi : b<n) :
    ∃ y l r z, Polar f y a b l r z := by
  obtain ⟨y,q⟩ := nonlinear h lt hi
  let g := fun u v => f (branch y a b u v)
  have eq (s t : Bool) :
      table (g false false) (g false true) (g true false) (g true true) s t = g s t := by
    cases s <;> cases t <;> rfl
  have u : branch y a b (y a) (y b)=y := by
    funext i
    by_cases ea : i=a
    · subst i;simp [branch]
    by_cases eb : i=b
    · subst i;simp [branch,ea]
    simp [branch,ea,eb]
  have v : branch y a b (y a) (!y b)=Integrals.flip y b := by
    funext i
    by_cases e : i=a
    · subst i;simp [branch,Integrals.flip,Nat.ne_of_lt lt]
    by_cases eb : i=b
    · subst i;simp [branch,Integrals.flip,e]
    simp [branch,Integrals.flip,e,eb]
  have w : branch y a b (!y a) (y b)=Integrals.flip y a := by
    funext i
    by_cases e : i=a
    · subst i;simp [branch,Integrals.flip]
    by_cases eb : i=b
    · subst i;simp [branch,Integrals.flip,e]
    simp [branch,Integrals.flip,e,eb]
  have r : branch y a b (!y a) (!y b)=Integrals.flip (Integrals.flip y a) b := by
    funext i
    by_cases e : i=a
    · subst i;simp [branch,Integrals.flip,Nat.ne_of_lt lt]
    by_cases eb : i=b
    · subst i;simp [branch,Integrals.flip,e]
    simp [branch,Integrals.flip,e,eb]
  have test : ((g (y a) (y b) ^^ g (y a) (!y b)) ^^
      (g (!y a) (y b) ^^ g (!y a) (!y b)))=true := by
    unfold g
    rw [u,v,w,r]
    exact q
  have t := truth (g false false) (g false true) (g true false) (g true true) (y a) (y b)
  simp only [eq] at t
  let l := g false false ^^ g false true
  let m := g false false ^^ g true false
  exact ⟨y,l,m,g false false ^^ (l && m),t test⟩

end Rule30.Transit.Lag
