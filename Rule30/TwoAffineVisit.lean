import Rule30.TwoAffineGrid

/-! The independent banks may grow forever. Their two flag streams
suffice to bound the first halt of any validated program. -/
namespace Rule30.Two.Affine
set_option Elab.async false

open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (Dispatch Gates Flags tables watch Ready)
open Schedule (loc walk lead limit)

variable {Q : Type} {d i a b : Nat} {p : Q → Instr Q} {z : Plan Q d} {q : State} {u : Row}

def X (z : Plan Q d) := walk (fun i => (phase z i).ux.run)
def Y (z : Plan Q d) := walk (fun i => (phase z i).uy.run)
def G (z : Plan Q d) : Gates := fun i => (phase z i).dispatch
def A (z : Plan Q d) (a : Nat) : Flags := fun i => pos (X z a i)
def B (z : Plan Q d) (b : Nat) : Flags := fun i => pos (Y z b i)
def program (z : Plan Q d) (a b : Nat) := tables (G z) (A z a) (B z b)
abbrev visit (z : Plan Q d) (a b : Nat) (q : State) := eval (program z a b) q

theorem phase.rep (z : Plan Q d) (i : Nat) : phase z (i+(d+1))=phase z i := by
  rw [phase,loc.rep];rfl

theorem stable (z : Plan Q d) (a b i : Nat) (l : lead d a b≤i) :
    program z a b (i+(d+1))=program z a b i := by
  have v : Schedule.Ordered (X z a) (d+1) := by
    apply walk.ordered
    · intro j;rw [phase.rep]
    exact fun j => (phase z j).ux.mono
  have w : Schedule.Ordered (Y z b) (d+1) := by
    apply walk.ordered
    · intro j;rw [phase.rep]
    exact fun j => (phase z j).uy.mono
  have r := v.bounded (max a b) (s:=0) (Nat.le_max_left a b) (i:=i) (by rw [Nat.zero_add];exact l)
  have s := w.bounded (max a b) (s:=0) (Nat.le_max_right a b) (i:=i) (by rw [Nat.zero_add];exact l)
  simp only [program,tables,G,A,B,phase.rep,pos,Nat.pos_iff_ne_zero,ne_eq,r,s]

theorem bound (e : ∀ j<i, visit z a b q j≠2) (h : visit z a b q i=2) :
    i≤limit d a b := Schedule.bound_of (stable z a b) e h

def before (z : Plan Q d) (a b : Nat) (q : State) (i : Nat) : Config Q :=
  ((phase z i).frame (visit z a b q i)).atBank (X z a i) (Y z b i)

def active (z : Plan Q d) (a b : Nat) (q : State) (i : Nat) :=
  (phase z i).enabled (visit z a b q i) (X z a i) (Y z b i)

theorem turn (h : active z a b q i) :
    visit z a b q (i+1)=(phase z i).next (visit z a b q i) (X z a i) (Y z b i) :=
  PairTest.correct _ _ _ _ h.1

theorem Valid.progress (v : Valid p z) (h : active z a b q i) :
    ¬stopped p (before z a b q i) ∧
    (if visit z a b q (i+1)=2 then stopped p (step p (before z a b q i)) else
      active z a b q (i+1) ∧ step p (before z a b q i)=before z a b q (i+1)) := by
  have k := v.all i _ _ _ h
  unfold before active
  rw [turn h]
  exact k

end Rule30.Two.Affine
