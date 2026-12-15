import Rule30.CompassBellCrestTempoFieldCarryClaveHeader

/-! The launch headers yield two unmarked decoys with opposite orientations, followed by the generated data pair. The first site controls the waiting time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {r : Nat → Row} {w : Word} {t k j i : Nat}

theorem Driven.low (g : Driven r w) (h : Earlier w j) :
    Read r (14*j) false true := by
  refine ⟨(g.phase h (by unfold answer tick;omega)).mpr (by omega),?_,?_⟩
  · have e := (g j h).1 (14*j+0) 0 (by decide) (by unfold tick;omega)
    rw [pulse _ _ _ (by decide)] at e
    exact congrArg (!·) e
  have e := (g j h).1 (14*j+3) 1 (by decide) (by unfold tick;omega)
  rw [pulse _ _ _ (by decide)] at e
  exact e

theorem Driven.high (g : Driven r w) (h : Earlier w j) :
    Read r (14*j+5) true false := by
  refine ⟨(g.phase h (by unfold answer tick;omega)).mpr (by omega),?_,?_⟩
  · have e := (g j h).1 (14*j+5) 0 (by decide) (by unfold tick;omega)
    rw [pulse _ _ _ (by decide)] at e
    exact congrArg (!·) e
  have e := (g j h).1 (14*j+6) 1 (by decide) (by unfold tick;omega)
  rw [pulse _ _ _ (by decide)] at e
  exact e

theorem Driven.selector (g : Driven r w) (h : Earlier w j) :
    r (tick j) 0=(!symbol w j) := by
  have e := (g j h).2 0 (by decide)
  rw [show tick j+0=14*j+10 by rfl,pulse _ _ _ (by decide)] at e
  exact e.trans (by cases symbol w j <;> decide)

theorem Driven.second (g : Driven r w) (h : Earlier w j) :
    r (tick j+1) 1=symbol w j := by
  have e := (g j h).2 1 (by decide)
  rw [show tick j+1=14*j+11 by rfl,pulse _ _ _ (by decide)] at e
  exact e.trans (by cases symbol w j <;> decide)

theorem Driven.final (g : Driven r w) (h : Earlier w j) :
    Read r (tick j) (symbol w j) (symbol w j) := by
  refine ⟨(g.phase h (by unfold answer;omega)).mpr (by unfold tick;omega),?_,?_⟩
  · rw [g.selector h,Bool.not_not]
  cases a : symbol w j
  · have e := (g (j+1) (advance h a)).1 (14*j+13) 1 (by decide) (by unfold tick;omega)
    rw [pulse _ _ _ (by decide)] at e
    exact e
  exact (g.second h).trans a

def selector (r : Nat → Row) (t : Nat) := !r t 0
def operand (r : Nat → Row) (t : Nat) := r (t+delay (selector r t)) 1
def Live (r : Nat → Row) (t : Nat) (w : Word) (i : Nat) :=
  shot r t ∧ (go (begin w) i).tape.head?=some (selector r t) ∧
    (go (begin w) (i+1)).tape.head?=some (operand r t) ∧
    (marked (go (begin w) (i+1)) ↔ (selector r t&&operand r t)=true)

theorem Driven.live (g : Driven r w) (h : Earlier w j) :
    Live r (14*j) w (turn w j) ∧ Live r (14*j+5) w (turn w j+2) ∧
    Live r (tick j) w (turn w j+4) ∧
    (loss r (answer j) ↔ marked (go (begin w) (turn w j+5))) := by
  obtain ⟨a,b,c⟩ := g.low h
  obtain ⟨d,e,f⟩ := g.high h
  obtain ⟨i,p,q⟩ := g.final h
  refine ⟨?_,?_,?_,?_⟩
  · rw [Live,operand,Clave.selector,b,c,test _ _ 1 (by decide)]
    exact ⟨a,(heads w j 0 (by decide)).2,(heads w j 1 (by decide)).2,by simp⟩
  · rw [Live,operand,Clave.selector,e,f,show turn w j+2+1=turn w j+3 by rfl,test _ _ 3 (by decide)]
    exact ⟨d,(heads w j 2 (by decide)).2,(heads w j 3 (by decide)).2,by simp⟩
  · rw [Live,operand,Clave.selector,p,q,show turn w j+4+1=turn w j+5 by rfl,test _ _ 5 (by decide)]
    exact ⟨i,(heads w j 4 (by decide)).2,(heads w j 5 (by decide)).2,by simp⟩
  rw [test _ _ 5 (by decide),g.signal h,and_iff_right rfl]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
