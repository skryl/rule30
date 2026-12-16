import Rule30.PentaTollSwiftPermit
import Rule30.PentaTollSwiftPressure

/-! A physically gated stationary installation. The second Toll
turn uses ordinary protected return at all ineligible slots.
The east may be completely arbitrary at those pickup dates. -/
namespace Rule30.Penta.Toll.Swift.Nine.Gate
open DoubleRelay.Bobbin
set_option Elab.async false

def unit (s : Two.Config (Fin Universal.size)) :=
  {Nine.unit s with admit := fixed.permit}

def cards := (unit Station.template.s).program

theorem periodic : Repeats cards fixed.period := by
  refine ⟨fixed.pos,fun j => ?_⟩
  have a := fixed.sameAddress j 1
  have b := fixed.permitPeriod (j+1) 1
  rw [Nat.mul_one] at a b
  simp only [cards,unit,Nine.unit,Sender.program,a,
    show j+fixed.period+1=j+1+fixed.period by omega,b]

def stock (r : Period) := input cards fixed.period r

theorem reads (x : Row) : receive cards x=fixed.listen (pickup x) := by
  funext j
  rw [←readBack]
  cases j with
  | zero => simp [receive,contacts,Code.listen]
  | succ j => rfl

theorem register (r : Period) (w : List Bool) (j : Nat) :
    let x := (stock r).row w
    run x (length*j) 4=(fixed.permit j && pickup x j) := by
  have a := ((periodic.ready r w).data j).1
  rw [reads] at a
  exact a

/-- Shut slots suppress all three output taps and the entire alarm
window, even if the corresponding raw eastern bit happens to be high. -/
theorem shut {x : Row} (e : Fits x cards) {j : Nat} (l : fixed.permit j=false) :
    run x (length*j) 4=false ∧
    (∀i,i<3 → voice x (3*j+i)=false) ∧
    (∀t,length*j≤t → t<length*(j+1) → ¬plate.fires (run x t)) := by
  have b : receive cards x j=false := by rw [reads,Code.listen,l];rfl
  refine ⟨(e.data j).1.trans b,?_,?_⟩
  · intro i a
    apply Bool.eq_false_iff.mpr
    intro h
    have d := admittedHigh e _ h
    rw [show (3*j+i)/3=j by omega,b] at d
    contradiction
  intro t h g fire
  obtain ⟨k,r,z⟩ := (e.fires t).mp fire
  have f : k=j := by unfold length at *;omega
  rw [f,mark,b] at z
  simp at z

def Returns (p : Two.CM.Table) (σ : Two.CM.State) (x : Row) :=
  fixed.Tests (Triad.beginAt (Triad.instanceFor p σ)) (pickup x) (voice x)

variable (p : Two.CM.Table) (σ : Two.CM.State) (x : Row)

theorem route (e : Fits x cards) (r : Returns p σ x) :
    fixed.Pipe (Triad.beginAt (Triad.instanceFor p σ)) (receive cards x) (voice x) := by
  have h := admittedHigh e
  rw [reads] at h ⊢
  exact Code.Tests.route r h

theorem ordered (e : Fits x cards) (r : Returns p σ x) :
    ((unit (Triad.instanceFor p σ)).flow x).Ordered := by
  intro k
  exact ⟨_,(route p σ x e r).fifo (Eye.begins _) (admittedHigh e) k⟩

theorem stationary (east : Period) (w : List Bool) (g : Returns p σ ((stock east).row w)) :
    let y := (stock east).row w
    (∀t,sparse (run y) t ↔ plate.fires (run y t)) ∧
    (plate.eventually y ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run y) t) ↔ Two.CM.Terminates p σ) := by
  let u := unit (Triad.instanceFor p σ)
  have e : Fits ((stock east).row w) cards := periodic.ready east w
  have o := ordered p σ _ e g
  exact ⟨fun t => (e.every t).1,(u.alarm e o).trans (Triad.universal p σ),
    (u.repeated e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Nine.Gate
