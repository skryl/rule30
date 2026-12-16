import Rule30.PentaTollSwiftRepeat
import Rule30.PentaTollSwiftStationary

/-! A fixed receiver for a uniform hold. The hypothesis constrains
only its open pickups. Labels, route trits and phase do not enter
the bit-level prescription for the eastern channel. -/
namespace Rule30.Penta.Toll.Swift.Nine.Repeat
open DoubleRelay.Bobbin
set_option Elab.async false

def unit (s : Two.Config (Fin Universal.size)) :=
  {Nine.unit s with admit := fixed.openAt}

def cards := (unit Station.template.s).program

theorem periodic : Repeats cards fixed.period := by
  refine ⟨fixed.pos,fun j => ?_⟩
  have a := fixed.sameAddress j 1
  have b := fixed.openPeriod (j+1) 1
  rw [Nat.mul_one] at a b
  simp only [cards,unit,Nine.unit,Sender.program,a,
    show j+fixed.period+1=j+1+fixed.period by omega,b]

def stock (east : Period) := input cards fixed.period east

theorem reads (x : Row) : receive cards x=fixed.filter (pickup x) := by
  funext j
  rw [←readBack]
  cases j with
  | zero => simp [receive,contacts,Code.filter]
  | succ j => rfl

theorem register (r : Period) (w : List Bool) (j : Nat) :
    let x := (stock r).row w
    run x (length*j) 4=(fixed.openAt j && pickup x j) := by
  have a := ((periodic.ready r w).data j).1
  rw [reads] at a
  exact a

def Returns (p : Two.CM.Table) (σ : Two.CM.State) (x : Row) :=
  fixed.Echo (Triad.beginAt (Triad.instanceFor p σ)) (pickup x) (voice x)

variable {p : Two.CM.Table} {σ : Two.CM.State} {x : Row}

theorem line (e : Fits x cards) (g : Returns p σ x) :
    fixed.Line (Triad.beginAt (Triad.instanceFor p σ)) (receive cards x) (voice x) := by
  have h := admittedHigh e
  rw [reads] at h ⊢
  exact g.line h

theorem ordered (e : Fits x cards) (g : Returns p σ x) :
    ((unit (Triad.instanceFor p σ)).flow x).Ordered :=
  fun k => ⟨_,(line e g).fifo (admittedHigh e) k⟩

theorem memory (e : Fits x cards) (g : Returns p σ x) : Remote x cards fixed.period := by
  have o := ordered e g
  let u := unit (Triad.instanceFor p σ)
  apply remote periodic e (o.late (u.consistent e))
  intro t d
  obtain ⟨j,l,a,_⟩ := (line e g).gaps (admittedHigh e) t d
  exact ⟨j,l,a⟩

theorem stationary (east : Period) (w : List Bool) (g : Returns p σ ((stock east).row w)) :
    let y := (stock east).row w
    (∀t,sparse (run y) t ↔ plate.fires (run y t)) ∧
    (plate.eventually y ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run y) t) ↔ Two.CM.Terminates p σ) := by
  let u := unit (Triad.instanceFor p σ)
  have e : Fits ((stock east).row w) cards := periodic.ready east w
  have o := ordered e g
  exact ⟨fun t => (e.every t).1,(u.alarm e o).trans (Triad.universal p σ),
    (u.repeated e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Nine.Repeat
