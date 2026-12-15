import Rule30.ForwardLoomWeavePage

/-! Each proved interval retains the two lower clock rays up to
the exact endpoint. This permits independent intervals to compose. -/
namespace Rule30.ForwardLoom.Weave
open HiddenTile
open Ruler (frame)

def Path (p n : Nat) (a b : Page) : Prop :=
  ∀ {x : Row} {j : Int}, a.On x j →
    (∀ t, t<n → Strip (frame x t) j 2 (pair (p+t))) ∧
    b.On (frame x n) j

theorem Path.add {p m n : Nat} {a b c : Page}
    (h : Path p m a b) (g : Path (p+m) n b c) : Path p (m+n) a c := by
  intro x j H
  obtain ⟨f,u⟩ := h H
  obtain ⟨e,v⟩ := g u
  refine ⟨?_,by rw [Ruler.add];exact v⟩
  intro t ht
  by_cases s : t<m
  · exact f t s
  have y := e (t-m) (by omega)
  rw [←Ruler.add,show m+(t-m)=t by omega,show p+m+(t-m)=p+t by omega] at y
  exact y

def scan (b : Page) : List Page → Nat → Page → Bool
  | [], p, a => a.check b p
  | c::cs, p, a => a.check c p && scan b cs (p+1) c

theorem checked {p : Nat} {a b : Page} {cs : List Page}
    (h : scan b cs p a=true) : Path p (cs.length+1) a b := by
  induction cs generalizing a p with
  | nil =>
    intro x j g
    have w := Page.step (t:=0) h (x:=x) (j:=j) (by rw [Ruler.origin];exact g)
    exact ⟨fun t ht => by simp at ht;subst t;exact w.1,w.2⟩
  | cons c cs ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [List.length_cons,show cs.length+1+1=1+(cs.length+1) by omega]
    refine Path.add (a:=a) (m:=1) ?_ (ih h.2)
    intro x j g
    have w := Page.step (t:=0) h.1 (x:=x) (j:=j) (by rw [Ruler.origin];exact g)
    exact ⟨fun t ht => by simp at ht;subst t;exact w.1,w.2⟩

end Rule30.ForwardLoom.Weave
