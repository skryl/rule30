import Rule30.MovingReelParity

/-! Two fixed head contacts normalize the returning packet. Every
user contact then takes part in a running XOR, including for an
all-zero word. At each contact we can read the literal command
and all three copies of the current checksum in the same row. -/
namespace Rule30.MovingReel
open ForwardLoom.Braid (view)

def railProgram (p : List Bool) := true::true::p

theorem railProgram.armed (p : List Bool) : true ∈ railProgram p := by simp [railProgram]
theorem railProgram.same (p : List Bool) : railParity (railProgram p)=railParity p := by
  simp [railProgram,railParity]

theorem railParity.append (q p : List Bool) :
    railParity (q++p)=(railParity q ^^ railParity p) := by
  induction q with
  | nil => simp [railParity]
  | cons b q ih => simp [railParity,ih,Bool.xor_assoc]

theorem coming.railProgram (q : List Bool) (s : Register) :
    coming (MovingReel.railProgram q) (s.advance sumStep)=showBit (railParity q) := by
  rw [coming.zero _ (sumStep.out _) (railProgram.armed _),railProgram.same]

def railTime (q : List Bool) (b : Bool) (p : List Bool) (k : Nat) :=
  duration (railProgram (q++b::p))*k+(farTime (railProgram (q++b::p))+10*(railProgram q).length)

variable {x y : Row} {s : Register} {q p : List Bool} {b : Bool}

theorem Yard.encounter (g : Yard x sumStep (railProgram (q++b::p)) s) (k : Nat) :
    Inbound (run x (railTime q b p k)) (railField sumStep (railProgram (q++b::p))) (b::p)
      (showBit (railParity q)) := by
  have u := Yard.stops (q:=railProgram q) (p:=b::p) g k
  rw [coming.railProgram] at u
  exact u

theorem Inbound.raw {v : Bool} (g : Inbound x y (b::p) (showBit v)) :
    x (atRail (b::p)-1)=(!b) ∧ ∀i : Fin 3,x (atRail (b::p)+i.val)=v := by
  refine ⟨g.read,?_⟩
  intro i
  have h (a : Bool) (j : Fin 3) :
      (pins (showBit a).a (showBit a).b (showBit a).c).testBit j.val=a := by decide +revert
  have u := g.2.1 i.val i.isLt
  rw [Int.zero_add,h _ i,view] at u
  exact u.symm

theorem Yard.reading (g : Yard x sumStep (railProgram (q++b::p)) s) (k : Nat) :
    let t := railTime q b p k
    let j := atRail (b::p)
    run x t (j-1)=(!b) ∧ ∀i : Fin 3,run x t (j+i.val)=railParity q :=
  (g.encounter k).raw

theorem Yard.summed (g : Yard x sumStep (railProgram p) s) (k : Nat) :
    Yard (run x (duration (railProgram p)*(k+1))) sumStep (railProgram p) (showBit (railParity p)) := by
  have e := g.each (k+1)
  rwa [progress.parity _ (railProgram.armed _),railProgram.same] at e

theorem Yard.test (g : Yard x sumStep (railProgram p) s) (t : Nat) :
    MovingReel.changed (railProgram p) (run x t) ↔ t=1589 ∧ selected s≠railParity p := by
  rw [g.answers (railProgram.armed p),railProgram.same]

end Rule30.MovingReel
