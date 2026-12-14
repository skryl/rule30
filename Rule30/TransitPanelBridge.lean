import Rule30.TransitPanelFront

/-!
Two neighboring panels overlap in one working bit. D of the upper
panel is A of the lower panel. A phase adjustment and the commands
for that shared bit depend only on the strict upper suffix. The
remaining lower operations and sensors can be chosen freely.
-/
namespace Rule30.Transit.Panel
open Ruler

variable {x y : Row} {j : Int}

theorem Matches.polar (h : Matches y x j) (t : Nat) :
    (frame y t j ^^ frame x t j)=(y j ^^ x j) := by
  by_cases e : y j=x j
  · have u : ∀ k≥j, y k=x k := by
      intro k a
      by_cases k' : k=j
      · rwa [k']
      exact h _ (by omega)
    simp [same u t j (Int.le_refl _),e]
  have d := (front (show Rightmost y x j from ⟨e,h⟩) t).1
  exact (show ∀ a b c d : Bool, a≠b → c≠d → (a ^^ b)=(c ^^ d) by decide) _ _ _ _ d e

structure Bridge where
  x : Row
  a : Int
  j : Int
  p : Nat
  up : Port
  down : Port
  first : Nat
  second : Nat
  high : Placed x a (j+3) p up first
  low : Placed x a j p down second

namespace Bridge
variable (v : Bridge)

def Ready (y : Row) := Matches y v.x v.j

theorem ready : v.Ready v.x := .refl _ _

def entry (y : Row) := read (frame y v.first) (v.j+3)
def target (y : Row) := read (frame y v.second) v.j

/-- Restore the common polarity between the two initial readings.
The right side of Matches.polar cancels out of this XOR. -/
def sign := (v.entry v.x).d ^^ (v.target v.x).a

def wire (g k : Program) : Program :=
  { initial := { k.initial with a := v.sign ^^ g.initial.d (v.entry v.x).a (v.entry v.x).b }
    command := fun n =>
      let u := (g.state n).act (v.entry v.x)
      { k n with op := { (k n).op with a := (g n).op.d u.a u.b } } }

theorem periodic {g k : Program} {m : Nat} (u : Loop g m) (w : Loop k m) :
    Loop (v.wire g k) (16*m) := by
  intro n
  simp only [wire,Program.state,u.sixteen n,w.sixteen n,u.again]

variable {v}

theorem Ready.upper (h : v.Ready y) : v.up.Ready (frame y v.first) := by
  rw [Port.Ready,v.high.1,v.high.2.1]
  exact fun k u => Matches.time h _ _ (by omega)

theorem Ready.lower (h : v.Ready y) : v.down.Ready (frame y v.second) := by
  rw [Port.Ready,v.low.1,v.low.2.1]
  exact Matches.time h _

theorem Ready.common (h : v.Ready y) :
    (v.entry y).a=(v.entry v.x).a ∧ (v.entry y).b=(v.entry v.x).b :=
  ⟨Matches.time h v.first (v.j+3) (by omega),Matches.time h v.first (v.j+3-1) (by omega)⟩

theorem Ready.polarity (h : v.Ready y) :
    ((v.entry y).d ^^ (v.target y).a)=v.sign := by
  have a := Matches.polar h v.first
  have b := Matches.polar h v.second
  simp only [entry,target,sign,read,Cells.read,cells,show v.j+3-3=v.j by omega]
  exact (show ∀ a b c d e : Bool, (a ^^ c)=e → (b ^^ d)=e →
    (a ^^ b)=(c ^^ d) by decide) _ _ _ _ _ a b

theorem Ready.shared (h : v.Ready y) (g k : Program) (n : Nat) :
    (((v.wire g k).state n).act (v.target y)).a=((g.state n).act (v.entry y)).d := by
  induction n with
  | zero =>
    simp only [Program.first,wire,Gate.act,h.common.1,h.common.2,← h.polarity]
    exact (show ∀ a b c : Bool, (a ^^ (b ^^ a ^^ c))=(b ^^ c) by decide) _ _ _
  | succ n ih =>
    rw [Program.next,Program.next,Gate.composed,Gate.composed]
    change ((((v.wire g k).state n).act (v.target y)).a ^^ ((v.wire g k) n).op.a)=_
    rw [ih]
    simp only [wire,Gate.act,h.common.1,h.common.2]

end Bridge
end Rule30.Transit.Panel
