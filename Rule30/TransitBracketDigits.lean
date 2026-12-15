import Rule30.TransitBracketLayouts

/-!
The Bell weights place every cluster of three distinct nonempty
words in an interval at least 1,430 ranks wide, provided the
highest word is silent. To see this, a smaller interval would
have to preserve the entire suffix beyond the first two letters.
-/
namespace Rule30.Transit.Bracket.Chime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open _root_.Rule30.Plan (Target)
open Bell (armed body digit base terminal)
open Queue.Filter (Mark)

variable {p : Target} {z j : Nat} {x y v w : Word} {a b c : Bool}

theorem high (p : Target) (z j : Nat) (b : Bool) (v : Word) :
    64*terminal z≤body p z j (b::v) := by
  have := (Bell.shape p z (j+1) v).1
  rw [body];omega

theorem split (l : body p z 0 (a::x)<body p z 0 (b::y))
    (h : body p z 0 (b::y)<body p z 0 (a::x)+1430) :
    body p z 1 x≤body p z 1 y ∧ body p z 1 y<body p z 1 x+24 := by
  rw [body,body,digit,digit] at l
  rw [body,body,digit,digit] at h
  simp only [Nat.zero_add] at l h
  omega

theorem suffix (x y : Word) (l : body p z 1 x≤body p z 1 y)
    (h : body p z 1 y<body p z 1 x+24) :
    x=[] ∧ y=[] ∨ ∃ a b v, x=a::v ∧ y=b::v := by
  cases x with
  | nil =>
    rw [body] at h
    cases y with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons b v =>
      have := high p z 1 b v
      have r : 12≤terminal z := by unfold terminal;omega
      omega
  | cons a v =>
    cases y with
    | nil =>
      rw [body] at l
      have := high p z 1 a v
      have r : 12≤terminal z := by unfold terminal;omega
      omega
    | cons b w =>
      have := (Bell.shape p z 2 v).2
      have := (Bell.shape p z 2 w).2
      rw [body,body,digit,digit] at l
      rw [body,body,digit,digit] at h
      rw [show 1+1=2 from rfl] at l h
      have e : body p z 2 v=body p z 2 w := by omega
      have d := congrArg (Bell.read 2) e
      rw [Bell.recovered,Bell.recovered] at d
      exact .inr ⟨a,b,v,rfl,by rw [d]⟩

def low (u r a b : Bool) := 65*base r b-base u a

def top (p : Target) (z : Nat) (v : Word) :=
  4096*body p z 2 v + 64*37 + 24 - 64*Bell.preview false (armed p 2) v.head?

theorem score (p : Target) (z : Nat) (a b : Bool) (v : Word) :
    body p z 0 (a::b::v)=top p z v+low (armed p 0) (armed p 1) a b := by
  have g : ∀ u r s a b : Bool, ∀ h : Option Bool,
      63-Bell.delta false u a r (some b)+64*(63-Bell.delta true r b s h)+64*Bell.preview false s h=
      64*37+24+low u r a b := by
    intro u r s a b h
    cases h with
    | none => decide +revert +kernel
    | some c => decide +revert +kernel
  rw [body,body,digit,digit,Bell.cost,Bell.cost,top,List.head?_cons]
  have q := g (armed p 0) (armed p 1) (armed p 2) a b v.head?
  rw [show Bell.odd 0=false by rfl,show Bell.odd (0+1)=true by rfl]
  rw [show 0+1+1=2 from rfl,show 0+1=1 from rfl]
  have u : Bell.preview false (armed p 2) v.head?≤38 := by
    cases v.head? with
    | none => rw [Bell.preview];decide
    | some c => cases c <;> cases armed p 2 <;> decide
  have r := (Bell.shape p z 2 v).1
  rw [terminal] at r
  omega

theorem silent (h : ¬Mark p (a::b::v)) : armed p 1=true → b=false := by
  intro g
  cases b with
  | false => rfl
  | true =>
    apply False.elim
    exact h ⟨1,of_decide_eq_true g,by cases a <;> rfl⟩

theorem scoreBound : ∀ u r a b c d e f : Bool, (r=true → f=false) →
    low u r a b < low u r c d → low u r c d < low u r e f →
    low u r a b + 1430≤low u r e f := by decide +kernel

end Rule30.Transit.Bracket.Chime
