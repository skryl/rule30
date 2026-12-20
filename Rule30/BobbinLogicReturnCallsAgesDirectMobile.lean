import Rule30.BobbinLogicReturnCallsAgesDirectInfer

/-! Drop the requirement that either control regenerate. For a fixed
middle, the passive history is still forced and must support a push. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

def exposed (p q : Digit) (s w : Tape) :=
  (p+q)::act (Normal.move p w) s

def possible (p q : Digit) (s w z : Tape) :=
  let t := act (Normal.move p w) s
  Sends (t++[0]) (Normal.move (p+q) z) (t++[0]) (rep z 5)

variable {p q : Digit} {s u v w : Tape}

theorem forced (p : Digit) (s u : Tape) :
    act u (p::s) = exposed p (root u) s (image u) := by
  rw [act,translate]
  rfl

/-- Arbitrary continuations and arbitrary passive paths. The middle
still has to give a valid multiplier on both rows of the data table. -/
theorem mobile (p : Digit) (s u v : Tape) (h : root v=0) :
    (∃t w, SendsTo (p::s) u t w ∧ SendsTo t v t (rep v 5)) ↔
    possible p (root u) s (image u) (image v) := by
  constructor
  · rintro ⟨t,w,a,b⟩
    rw [←a.1,forced] at b
    exact (storage 5 h).mp b
  intro g
  refine ⟨_,below u (p::s),⟨forced p s u,rfl⟩,?_⟩
  exact (storage 5 h).mpr g

/-- The test is invariant under the literal spelling of both words. -/
theorem mobileSpell (p q : Digit) (s w z : Tape) :
    (∃t r, SendsTo (p::s) (spell q w) t r ∧
      SendsTo t (spell 0 z) t (rep (spell 0 z) 5)) ↔
    possible p q s w z := by
  have h : root (spell 0 z)=0 := by rw [root,spells]
  rw [mobile p s _ _ h,root,image,image,spells,spells]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
