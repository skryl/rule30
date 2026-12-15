import Rule30.TwoSixFinal
import Rule30.TwoDuplexSignEdit

/-!
One fixed program and two raw test pins. The lower inverse does not
consult the answer. The final two low rays are padding for the
seven-tick selector, so only the plain row needs those rays.
-/
namespace Rule30.Two.Six.Final
open Ruler Chain Rotor
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (aim)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm (src)
open Duplex.Signed (origin)
open Cell (Job)

variable {m : Nat}

def outcomes (z : Job m) : Chain.Pair := (z.alarm true,z.alarm false)
def n (z : Job m) := size z+1
def startAt (z : Job m) := origin (n z)-2
def tape (z : Job m) := words (bus z) (outcomes z) (size z)
def goal (z : Job m) := Duplex.load (startAt z) (tape z)
def plan (z : Job m) := aim (base (startAt z)) (goal z) (startAt z) 1 (16*n z)

def input (z : Job m) (a b : Bool) : Row := fun i =>
  let j := startAt z
  if i=j+1 then a else if i=j+2 then b else if i=j+3 then !a else plan z i

def physical (z : Job m) :=
  input z (Cell.sense z.mode z.low).1 (Cell.sense z.mode z.low).2

theorem location (z : Job m) : startAt z=src (n z)+2*(8*size z+7:Int) := by
  rw [← Duplex.Signed.endPoint]
  unfold startAt Duplex.pos n
  omega

theorem portsAt (z : Job m) (a b : Bool) :
    let j := startAt z
    let x := input z a b
    x j=true ∧ x (j+1)=a ∧ x (j+2)=b ∧ x (j+3)=(!a) := by
  simp [input,plan,aim.outside _ _ _ _ _ (startAt z) (Or.inr (Int.le_refl _)),base,
    show startAt z≠startAt z+1 by omega,show startAt z≠startAt z+2 by omega,
    show startAt z≠startAt z+3 by omega]

theorem launch (z : Job m) (a b : Bool) (g : (a && b)=false) :
    let x := frame (input z a b) 1
    x (startAt z)=(!(a || b)) ∧ x (startAt z+1)=true := by
  obtain ⟨a0,a1,a2,a3⟩ := portsAt z a b
  dsimp only
  rw [tick,tick,show startAt z+1+1=startAt z+2 by omega,show startAt z+1+2=startAt z+3 by omega,
    a0,a1,a2,a3]
  exact (show ∀ a b : Bool, (a && b)=false → localRule true a b=(!(a || b)) ∧
    localRule a b (!a)=true by decide) a b g

theorem lower (z : Job m) (a b : Bool) (i : Int)
    (lo : startAt z-16*n z≤i) (hi : i<startAt z) :
    frame (input z a b) 1 i=goal z i := by
  let j := startAt z
  have e (k : Int) (l : k≤j) : input z a b k=plan z k := by
    unfold j at l
    simp only [input,if_neg (by omega : k≠startAt z+1),if_neg (by omega : k≠startAt z+2),
      if_neg (by omega : k≠startAt z+3)]
  have same : frame (input z a b) 1 i=frame (plan z) 1 i := by
    unfold j at e
    rw [tick,tick,e _ (by omega),e _ (by omega)]
    by_cases p : i+2≤startAt z
    · rw [e _ p]
    rw [show i+1=startAt z by omega,show plan z (startAt z)=true by
      rw [plan,aim.outside _ _ _ _ _ _ (by omega),base,decide_eq_true rfl]]
    simp [localRule]
  exact same.trans (aim.correct _ _ _ _ _ _ (by omega) hi)

theorem primed (z : Job m) (a b : Bool) (g : (a && b)=false) :
    Live (frame (input z a b) 1) (startAt z) (bus z) (outcomes z) (size z) := by
  refine ⟨Duplex.prepared _ _ ?_,(launch z a b g).2⟩
  intro i lo hi
  rw [length] at lo
  exact lower z a b i lo hi

theorem ready (z : Job m) :
    Live (frame (physical z) 1) (startAt z) (bus z) (outcomes z) (size z) ∧
    frame (physical z) 1 (startAt z)=z.answer :=
  ⟨primed _ _ _ (valid z),(launch _ _ _ (valid z)).1⟩

theorem timing (z : Job m) : 1+(8*size z+7)=8*n z := by unfold n;omega

theorem pick_alarm (z : Job m) (b : Bool) : pick (outcomes z) b=z.alarm b := by
  cases b <;> rfl

theorem arrival (z : Job m) (a b : Bool) (g : (a && b)=false) :
    let y := frame (input z a b) (8*n z)
    y (src (n z))=z.alarm (!(a || b)) ∧ y (src (n z)+1)=true := by
  have h := (primed z a b g).finish
  dsimp only at h ⊢
  rw [← add,timing,(launch z a b g).1,pick_alarm,
    show addr (startAt z) (size z)-14=src (n z) by rw [addr,location];omega] at h
  exact h

theorem signal (z : Job m) :
    frame (physical z) (8*n z) (src (n z))=z.alarm z.answer ∧
      Duplex.Signed.guarded (physical z) (n z) := arrival _ _ _ (valid z)

end Rule30.Two.Six.Final
