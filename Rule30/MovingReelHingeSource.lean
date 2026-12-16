import Rule30.MovingReelHinge

/-!
A double decrement inside an arbitrary two-counter table. At label
n the Y test always continues to r. At label z its zero exit is h.
The first command at q chooses between these instructions.
-/
namespace Rule30.MovingReel.Hinge
open Ballot (Code)
open Needle (Glyph word)

variable {Q : Type}

structure Pair (p : Q → Two.Instr Q) (q n z r h : Q) : Prop where
  enter : p q=.decX n z
  keep : p n=.decY r r
  check : p z=.decY r h
  next : ¬p r=.halt
  done : p h=.halt

def extra (n : Nat) := 2^n-1
def succState (r : Q) (s : Two.Config Q) : Two.Config Q := ⟨r,s.x-1,s.y-1⟩

variable {p : Q → Two.Instr Q} {n z r h : Q} (s : Two.Config Q)
variable (e : Pair p s.pc n z r h)

theorem nonzero (i : Nat) : 0<extra i ↔ i≠0 := by
  constructor
  · rintro a rfl;contradiction
  exact Clasp.positive

theorem absent (i : Nat) : extra i=0 ↔ i=0 := by have := nonzero i;omega

theorem count (i : Nat) : extra i+1=2^i := Nat.sub_add_cancel (Nat.two_pow_pos _)

include e

theorem first :
    Two.step p s=⟨if 0<extra s.x then n else z,s.x-1,s.y⟩ := by
  simp only [Two.step,e.enter,nonzero]
  by_cases d : s.x=0 <;> simp [d]

theorem second :
    Two.step p (Two.step p s)=
      if s.x=0 ∧ s.y=0 then succState h s else succState r s := by
  rw [first s e]
  by_cases d : s.x=0 <;> by_cases f : s.y=0 <;>
    simp [Two.step,nonzero,d,f,e.keep,e.check,succState]

theorem stopped : Two.stopped p (Two.step p (Two.step p s)) ↔ s.x=0 ∧ s.y=0 := by
  rw [Two.stopped,second s e]
  split <;> simp_all [succState,e.done,e.next]

theorem hand (u : Code) :
    let a := carry (extra s.x) (extra s.y) u
    let b := input (extra s.x) (extra s.y) u
    a 9=b 9 ∧ (if b 9 then n else z)=(Two.step p s).pc ∧
      p (Two.step p s).pc=.decY r (if b 9 then r else h) := by
  have f := handoff (extra s.x) (extra s.y) u
  dsimp only
  rw [f.2.2.1,f.1,first s e]
  by_cases d : 0<extra s.x <;> simp [d,e.keep,e.check]

theorem alarm (u : Code) :
    Rotor.Front.Pair.Compass.Growth.Counter.Stop.detector.eventually
      (build (extra s.x) (extra s.y) u) ↔ Two.stopped p (Two.step p (Two.step p s)) := by
  rw [(signal _ _ u).correct,absent,absent,stopped s e]

end Rule30.MovingReel.Hinge
