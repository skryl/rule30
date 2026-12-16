import Rule30.TrackBeaconFamily

/-! Even with regular preprocessing of the original tape and all
three infinite eastern movies, no search for a phase-gated event in
the moving row of any of these preparations can recognize halting. -/
namespace Rule30.TrackBeacon.Residue.Deck.Drive
open Automaton
open Ruler (frame)
set_option Elab.async false

structure Initial (n : Nat) where
  first : Word
  length : Nat
  transition : Fin n → Fin n
  warnings : Stream
  queue : Stream
  compressed : Stream

variable {n : Nat}
abbrev Rule (n : Nat) := Initial n → Drive → Nat → Row → Prop

def initial (b : Int) (k : Nat) (a : Automaton n) (w : Word) : Initial n :=
  ⟨w.take k,w.length,scan a w,trace b (beacon.row w),trace b (standard.row w),
    trace b (span.row w)⟩

def reports (b : Int) (k m : Nat) (a : Automaton n) (rule : Rule n) (w : Word) :=
  ∃d : Drive,d.usual ∧ ∃t,rule (initial b k a w) d (t%m) (frame (d.row w) t)

theorem falseReport (b : Int) (k : Nat) {m : Nat} (h : 0<m) (a : Automaton n) :
    ∃x y,k<x ∧ x<y ∧ ¬Done reverse y x ∧ Done reverse x y ∧
      ∀rule : Rule n,reports b k m a rule (fixed x y) → reports b k m a rule (fixed y x) := by
  obtain ⟨x,y,l,e,no,yes,r,f⟩ := allThree b k h a
  have u := f beacon (.inl rfl)
  have v := f standard (.inr (.inl rfl))
  have w := f span (.inr (.inr rfl))
  have init : initial b k a (fixed y x)=initial b k a (fixed x y) := by
    rw [initial,initial,u.first,u.size,r,u.movie,v.movie,w.movie]
  refine ⟨x,y,l,e,no,yes,?_⟩
  rintro rule ⟨d,p,t,g⟩
  obtain ⟨D,⟨z,rfl⟩,s⟩ := (f d p).align
  refine ⟨d,p,m*z+t,?_⟩
  rw [init,Nat.mul_add_mod_self_left,Ruler.add,s]
  exact g

theorem noPeriodic (b : Int) (k : Nat) {m : Nat} (h : 0<m) (a : Automaton n)
    (rule : Rule n) :
    ¬∀x y,reports b k m a rule (fixed x y) ↔ Done reverse x y := by
  intro j
  obtain ⟨x,y,_,_,no,yes,f⟩ := falseReport b k h a
  exact no ((j y x).mp (f rule ((j x y).mpr yes)))

end Rule30.TrackBeacon.Residue.Deck.Drive
