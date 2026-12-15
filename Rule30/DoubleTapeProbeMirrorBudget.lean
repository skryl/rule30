import Rule30.DoubleTapeProbeMirrorDigits

/-! Quantitative interface. Every mixed operation is either a
single uninterrupted run or two runs with one actual site changed
between them. The unique edit is at a zero measurement. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
set_option Elab.async false

def Leg (z y : Memory) (k : Nat) :=
  ∃ t, 2*radix k≤t ∧ t<13*radix k ∧
    (y=advance z t ∨
      ∃ u, 0<u ∧ u<t ∧
      let w := advance z u
      let v := setPin w (!pin w)
      test w (k+1)=true ∧ (∀ j, v.cells j≠w.cells j ↔ j= -1) ∧
      y=advance v (t-u))

variable {z : Memory}

theorem Valid.leg (h : Valid z) (k : Nat) (b : Bool) :
    Leg z (Mirror.change z k b) k := by
  let s := if extra z k then 3*radix k else 2*radix k
  have e : Mirror.grow z k=advance z s := cycles ..
  have v := radix.min k
  have sl : 2*radix k≤s ∧ s≤3*radix k := by unfold s;split <;> omega
  rw [Mirror.change]
  split
  · exact ⟨s,sl.1,by omega,Or.inl e⟩
  by_cases p : b=pin (Mirror.grow z k)
  · refine ⟨s+1,by omega,by omega,Or.inl ?_⟩
    rw [p,straight,e,←advance.add]
  let y := Mirror.grow z k
  have q : b= !pin y := (show ∀ l r : Bool, l≠r → l= !r by decide) _ _ p
  let first := length y (k+1)
  let last := length (Mirror.cross y (k+1)) (k+1)+wait y (k+1)+1
  have r := reversal y (k+1)
  have ub : first+last<5*radix (k+1) := r.1
  have u : 0<last := by unfold last;omega
  rw [radix.double] at ub
  refine ⟨s+first+last,by omega,by omega,Or.inr ⟨s+first,by omega,by omega,?_⟩⟩
  have x := (h.grow k).1
  have a := x.stop (k+1)
  rw [advance.add,←e]
  change test (Mirror.stop y (k+1)) (k+1)=true ∧ _
  refine ⟨a.2.2,?_,?_⟩
  · intro j
    rw [setPin.single (x.after first)]
    simp
  have eq : pin (advance (Mirror.grow z k) first)=pin y := x.same first
  rw [q,eq,show s+first+last-(s+first)=last by omega]
  exact r.2

theorem physical (z : Memory) (k : Nat) (h : Valid z) (cmd : Nat → Bool) (n : Nat) :
    let x := execute z k cmd n
    let y := execute z k cmd (n+1)
    Leg x y (k+n) ∧
    read y (k+n+1)=update (cmd n) (read x (k+n)) ∧
    (test x (k+n)=true ↔ read x (k+n)=0) := by
  have w := (h.run k cmd n).1
  have a := w.update (k+n) (cmd n)
  dsimp only [execute]
  exact ⟨w.leg ..,by rw [w.read,a.1.read,a.2],by rw [w.read,w.zero]⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror
