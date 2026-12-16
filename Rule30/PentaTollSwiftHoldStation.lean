import Rule30.PentaTollSwiftHoldFlow
import Rule30.PentaTollSwiftHoldLine
import Rule30.PentaTollSwiftHoldPeriod
import Rule30.PentaTollSwiftRepeatStation

/-! Fixed periodic control for the 719-state interpreter. A single
raw pickup per group is used internally on the slot chosen by the
western schedule. Only transport to those pickup cells is assumed. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Nine.Repeat (unit)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def cards := plan (unit Station.template.s)

theorem periodic : Repeats cards Nine.fixed.period := by
  refine ⟨Nine.fixed.pos,Nine.fixed.aligned,fun j => ?_⟩
  have a := Nine.fixed.sameAddress j 1
  have b := Nine.fixed.openPeriod j 1
  rw [Nat.mul_one] at a b
  simp only [cards,plan,unit,Nine.unit,Sender.program,a,b]

def stock (east : Period) := input cards Nine.fixed.period east

def sample (x : Row) (g : Nat) :=
  if g=0 then false else run x (417222*g-344) 220

theorem current (x : Row) (j : Nat) : wire x j=sample x (j/3) := by
  rw [wire,sample]
  split
  · rename_i z
    rw [z,Nat.mul_zero,contacts]
  rw [timestamp _ _ (by omega),show length*(3*(j/3))=417222*(j/3) by unfold length;omega]

theorem register (r : Period) (w : List Bool) (j : Nat) :
    let x := (stock r).row w
    run x (length*j) 4=sample x (j/3) :=
  ((periodic.ready r w).data j).trans (current _ _)

theorem filter (x : Row) : receive cards x=Nine.fixed.filter (fun j => sample x (j/3)) := by
  funext j
  rw [receive,current]
  rfl

def Returns (p : Two.CM.Table) (σ : Two.CM.State) (x : Row) :=
  Nine.fixed.Single (Triad.beginAt (Triad.instanceFor p σ)) (sample x) (voice x)

variable {p : Two.CM.Table} {σ : Two.CM.State} {x : Row}

theorem line (e : Fits x cards) (g : Returns p σ x) :
    Nine.fixed.Line (Triad.beginAt (Triad.instanceFor p σ)) (receive cards x) (voice x) := by
  have h := active e
  rw [filter] at h ⊢
  exact g.line h

theorem ordered (e : Fits x cards) (g : Returns p σ x) :
    (flow (unit (Triad.instanceFor p σ)) x).Ordered :=
  fun k => ⟨_,(line e g).fifo (active e) k⟩

theorem stationary (east : Period) (w : List Bool) (g : Returns p σ ((stock east).row w)) :
    let y := (stock east).row w
    (∀t,sparse (run y) t ↔ plate.fires (run y t)) ∧
    (plate.eventually y ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run y) t) ↔ Two.CM.Terminates p σ) := by
  let u := unit (Triad.instanceFor p σ)
  have e : Fits ((stock east).row w) cards := periodic.ready east w
  have o := ordered e g
  exact ⟨fun t => (e.every t).1,(alarm u e o).trans (Triad.universal p σ),
    (repeated u e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Hold
