import Rule30.PentaTollSwiftSender

/-! One fixed common installation. Inputs occur in a finite
word on its eastern edge. The only unproved requirement is
the order of the labels of actual highs, across all time. -/
namespace Rule30.Penta.Toll.Swift
open Station (machine template)
open DoubleRelay.Bobbin
set_option Elab.async false

def sender {Q : Type} (u : Station.Driver Q) : Sender Q := ⟨u.p,u.s,u.label,fun _ => true⟩

theorem periodic {Q : Type} (u : Station.Driver Q) :
    Repeats (sender u).program u.c.size := by
  refine ⟨Nat.zero_lt_of_lt u.c.large,?_⟩
  intro j
  have a : u.label (j+u.c.size)=u.label j := Pitch.phaseLetter u.c u.d j
  simp only [Sender.program,sender,a]

theorem outputPeriod {Q : Type} (u : Station.Driver Q) (k : Nat) :
    (sender u).output (k+3*u.c.size)=(sender u).output k := by
  rw [Sender.output,Sender.output,show (k+3*u.c.size)%3=k%3 by omega,
    show (k+3*u.c.size)/3=k/3+u.c.size by omega]
  have a : u.label (k/3+u.c.size)=u.label (k/3) := Pitch.phaseLetter u.c u.d (k/3)
  simp only [sender,a]

def stock (r : Period) := input (sender template).program template.c.size r
def pickup (x : Row) (j : Nat) := if j=0 then false else run x (length*j-344) 220

theorem readBack (x : Row) : contacts x=pickup x := by
  funext j
  by_cases b : j=0
  · rw [b,contacts,pickup,if_pos rfl]
  rw [pickup,if_neg b]
  exact timestamp x j (by omega)

theorem raw {Q : Type} (u : Station.Driver Q) (x : Row) :
    ((sender u).flow x).Ordered ↔
      ∀k,∃j,Eye.record u.label (pickup x) 0 j=
        Triad.beginAt u.s++Eye.record (sender u).output (voice x) 0 k := by
  rw [←readBack]
  exact Iff.rfl

variable (p : Two.CM.Table) (σ : Two.CM.State) (x : Row)

def FIFO :=
  ∀k,∃j,Eye.record template.label (pickup x) 0 j=
    Triad.beginAt (Triad.instanceFor p σ)++Eye.record (sender template).output (voice x) 0 k

theorem order_iff : ((sender (machine p σ)).flow x).Ordered ↔ FIFO p σ x := by
  rw [raw]
  unfold FIFO sender Sender.output machine template
  exact Iff.rfl

theorem universal (h : Fits x (sender template).program) (g : FIFO p σ x) :
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  let u := sender (machine p σ)
  have e : Fits x u.program := h
  have o := (order_iff p σ x).mpr g
  exact ⟨fun t => (e.every t).1,(u.alarm e o).trans (Triad.universal p σ),
    (u.repeated e o).trans (Triad.universal p σ)⟩

theorem stationary (east : Period) (w : List Bool) (g : FIFO p σ ((stock east).row w)) :
    let x := (stock east).row w
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) :=
  universal p σ _ ((periodic template).ready east w) g

end Rule30.Penta.Toll.Swift
