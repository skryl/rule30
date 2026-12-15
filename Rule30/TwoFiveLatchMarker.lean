import Rule30.TwoFiveLatchRun

/-!
Two finite words, tested every tick at velocity −6/13. One recognizes
a false terminal with a previously won packet. The other recognizes
the very instant a new conjunction succeeds. Both exclude the idle
rotation and all off-phase hits for arbitrary exteriors.
-/
namespace Rule30.Two.Feedback.Five.Latch.Marker
open Recurrent Packet Plan.Packed

def site (t : Nat) : Int := -4-↑(6*t/13)

inductive Kind where
  | stored
  | first
  deriving DecidableEq

namespace Kind
variable (m : Kind)

def width (m : Kind) : Nat := if m=.first then 12 else 10
def word (m : Kind) : Nat := if m=.first then 2857 else 225
def wanted (m : Kind) : State := if m=.first then 4 else 0
def command (m : Kind) : Test := ⟨true,decide (m=.first)⟩
def seen (m : Kind) (x : Row) (t : Nat) := Has (run x t) (site t) m.width m.word

def detector (m : Kind) : Detector :=
  ⟨-4,List.ofFn fun i : Fin m.width => m.word.testBit i.val,by cases m <;> decide⟩

theorem read (x : Row) (t : Nat) :
    m.seen x t ↔ m.detector.fires (fun i => run x t (i-↑(6*t/13))) := by
  simp only [seen,Has,detector,Detector.fires,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn,site]
  constructor
  · intro h i
    rw [show (-4:Int)+i.val-↑(6*t/13)= -4-↑(6*t/13)+i.val by omega]
    exact (h i.val (by simpa using i.isLt)).symm
  intro h i l
  have z := (h ⟨i,by simpa using l⟩).symm
  simpa only [show (-4:Int)+i-↑(6*t/13)= -4-↑(6*t/13)+i by omega] using z

theorem advance (x : Row) (k j : Nat) :
    m.seen x (13*k+j) ↔ m.seen (frame x k) j := by
  unfold seen Has frame
  simp only [translate,run_add,site]
  have eq (i : Nat) : (-4:Int)-↑(6*(13*k+j)/13)+i= -4-↑(6*j/13)+i-6*k := by omega
  simp only [eq]

private def possible (m : Kind) (z n : Nat) (j : Fin 13) : Bool :=
  let v := j.val
  let d := v+6*v/13
  let a := evolve z v
  decide (∀ i : Fin m.width, d≤15+i.val → 15+i.val-d+2*v<n →
    m.word.testBit i.val=a.testBit (15+i.val-d))

private theorem necessary {x : Row} {n z : Nat} {j : Fin 13}
    (h : Has x (-19) n z) (v : m.seen x j.val) : m.possible z n j=true := by
  apply decide_eq_true
  intro i w l
  have e := h.after (m:=n-2*j.val) j.val (by omega)
  rw [v i.val i.isLt,e _ (by omega),site]
  congr 1 <;> omega

set_option maxHeartbeats 8000000 in
private theorem early (a : Test) (s : State) (j : Fin 13) :
    m.possible (a.first s) 27 j=true → j.val=0 ∧ s=m.wanted ∧ a=m.command := by
  rcases a with ⟨b,c⟩
  cases m <;> decide +revert +kernel

set_option maxHeartbeats 8000000 in
private theorem late (a : Test) (s : State) (j : Fin 13) :
    m.possible (join 1 19 140453 (evolve (a.first s) 13)) 26 j=false := by
  rcases a with ⟨b,c⟩
  cases m <;> decide +revert +kernel

theorem exact {x y : Row} {a : Test} {s : State} (h : a.gate.Live x y s)
    {j : Nat} (l : j<26) :
    m.seen x j ↔ j=0 ∧ s=m.wanted ∧ a=m.command := by
  obtain ⟨p,q⟩ := windows h
  constructor
  · intro e
    by_cases z : j<13
    · exact early m a s ⟨j,z⟩ (necessary m p e)
    let k : Fin 13 := ⟨j-13,by omega⟩
    rw [show j=13*1+k.val by change j=13*1+(j-13);omega,advance m] at e
    have r := necessary m (j:=k) q e
    rw [late] at r
    contradiction
  rintro ⟨rfl,rfl,rfl⟩
  intro i hi
  have eq : ∀ u : Fin m.width, m.word.testBit u.val=
      (Test.first m.command m.wanted).testBit (15+u.val) := by cases m <;> decide +kernel
  have e := eq ⟨i,hi⟩
  change m.word.testBit i = (Test.first m.command m.wanted).testBit (15+i) at e
  have e' : m.width≤12 := by cases m <;> decide
  rw [e,p _ (by omega)]
  change x _ = x (-4+i)
  congr 1 <;> omega

private theorem gap (s : State) (j : Fin 13) :
    m.possible (join 1 19 140453 (packet s)) 27 j=false := by
  cases m <;> decide +revert +kernel

theorem idle {x : Row} {s : State}
    (u : Has x (-19) 19 140453) (v : Has x 0 8 (packet s))
    {j : Nat} (l : j<13) : ¬m.seen x j := by
  intro e
  have r := necessary m (j:=⟨j,l⟩) (u.append v) e
  rw [gap] at r
  contradiction

end Kind

def seen (x : Row) (t : Nat) := Has (run x t) (site t) 10 225
def detector := Kind.stored.detector

theorem read (x : Row) (t : Nat) :
    seen x t ↔ detector.fires (fun i => run x t (i-↑(6*t/13))) := Kind.stored.read _ _

theorem advance (x : Row) (k j : Nat) :
    seen x (13*k+j) ↔ seen (frame x k) j := Kind.stored.advance _ _ _

theorem exact {x y : Row} {a : Test} {s : State} (h : a.gate.Live x y s)
    {j : Nat} (l : j<26) :
    seen x j ↔ j=0 ∧ s=0 ∧ a=⟨true,false⟩ := Kind.stored.exact h l

end Rule30.Two.Feedback.Five.Latch.Marker
