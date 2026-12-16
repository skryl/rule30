import Rule30.PentaTollEyeAccepted

/-! One fixed periodic labeling, one raw eastern input and one
raw western output. Service times and groupings are unspecified.
Only equality of finite lists of labels is required. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile.Holly.Home (period)
open Station (machine cable template)
open DoubleRelay.Bobbin
set_option Elab.async false

def pickup (D : Nat) (x : Row) (j : Nat) :=
  if j=0 then false else run x (period*(D*j)-344) 220

def queue {α : Type} (D : Nat) (labels : Nat → α) (w : List α) (x : Row) :=
  ∀k,∃j,record labels (pickup D x) 0 j=w++record labels (lamp x) 0 k

theorem rawOrder {Q : Type} (u : Station.Driver Q) (x : Row) :
    Ordered u x ↔ queue u.shared.D u.label (Triad.beginAt u.s) x := by
  have a : u.contacts x=pickup u.shared.D x := by
    funext j
    by_cases b : j=0
    · rw [b,Station.Driver.contacts,pickup,if_pos rfl,if_pos rfl]
    rw [pickup,if_neg b]
    exact u.contactTime j (by omega)
  unfold Ordered Matched received sentOut queue
  rw [a]

def FIFO (p : Two.CM.Table) (σ : Two.CM.State) (x : Row) :=
  queue cable.D template.label (Triad.beginAt (Triad.instanceFor p σ)) x

variable (p : Two.CM.Table) (σ : Two.CM.State) (x : Row)

theorem order_iff : Ordered (machine p σ) x ↔ FIFO p σ x := by
  rw [rawOrder,Station.constant]
  exact Iff.rfl

theorem universalOrder (h : accepts x) (g : FIFO p σ x) :
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  have e := initial p σ x h
  have o := (order_iff p σ x).mpr g
  exact ⟨fun t => ((machine p σ).every e t).1,
    (o.accepted e).trans (Triad.universal p σ),
    (o.repeated e).trans (Triad.universal p σ)⟩

theorem labelPeriod {Q : Type} (u : Station.Driver Q) (j : Nat) :
    u.label (j+u.shared.N)=u.label j := Pitch.phaseLetter u.c u.d j

theorem scheduledLabels (j : Nat) : template.label (j+cable.N)=template.label j := by
  rw [←show template.shared=cable from rfl]
  exact labelPeriod template j

theorem sufficientOrder (r : Period) (w : List Bool) (g : FIFO p σ ((input r).row w)) :
    plate.eventually ((input r).row w) ↔ Two.CM.Terminates p σ :=
  (universalOrder p σ _ (available r w) g).2.1

end Rule30.Penta.Toll.Eye
