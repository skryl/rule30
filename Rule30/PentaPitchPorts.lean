import Rule30.PentaPitchSlide

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}
variable {α : Type} {u : Option α} {a : α} {L : List (Option α)}

abbrev Points := Nat → Row × Bool

def present (c : Code Q) (d : Token Q) (f : Points) (j : Nat) :=
  if (f j).2 then some (letter c d j) else none

def flag (p : Program Q) (c : Code Q) (d : Token Q) (f : Points) (j : Nat) :=
  Triad.alert p (letter c d j) && tap (f j).1 (f j).2 (column false)

def high (p : Program Q) (c : Code Q) (d : Token Q) (f : Points) (j h : Nat) :=
  enabled p c (letter c d j) h ∧ tap (f j).1 (f j).2 h=true

def control (p : Program Q) (c : Code Q) (d : Token Q) (j : Nat) :=
  Triad.toggle p (letter c d j)

structure Supply (p : Program Q) (c : Code Q) (d : Token Q) where
  stock : Nat → Row
  roll : ∀j,Routing.Op.LeftEq (stock j) (western c.size (control p c d j) false (stock (j+1)))

/-- One bit per slot. After initialization all high admissions
are literally the masked taps of the earlier blocks. -/
structure Wired (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q)
    (w : Supply p c d) (f : Points) : Prop where
  row : Held (f 0).1 (w.stock 0) (phase false)
  initial : ∀j,j<(start c s).length →
    ((f j).2=true ↔ ∃a,(start c s)[j]?=some (some a))
  advance : ∀j,(f (j+1)).1=next c.size (f j).1 (f j).2
  delay : ∀j h,h<width c.size →
    ((f ((start c s).length+width c.size*j+h)).2=true ↔ high p c d f j h)

variable {c : Code Q} {d : Token Q} {s₀ : Two.Config Q} {w : Supply p c d} {f : Points}

theorem initial (g : Wired p c d s₀ w f) :
    slide (present c d f) 0 (start c s₀).length=start c s₀ := by
  apply extSlide
  intro j l a
  rw [Nat.zero_add,present]
  constructor
  · intro e
    split at e
    · rename_i b
      obtain ⟨a',r⟩ := (g.initial j l).mp b
      rw [startRead c s₀ d a' j r] at e
      rwa [←Option.some.inj e]
    contradiction
  intro e
  rw [if_pos ((g.initial j l).mpr ⟨a,e⟩),startRead c s₀ d a j e]

theorem prepare {j : Nat} (r : Held (f j).1 (w.stock j) (phase q)) :
    Ready c.size (control p c d j) q (f j).1 (w.stock (j+1)) :=
  ⟨r.base.trans (w.roll j),r.data⟩


end Rule30.Penta.Pitch
