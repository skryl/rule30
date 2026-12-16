import Rule30.PentaMirrorBoundary

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate sparse)
open Toll.Station (machine cable lifted uniform initialMask)
open Rule30.HiddenTile.Holly.Home (period)
variable (p : Two.CM.Table) (σ : Two.CM.State)
open Toll.Station (Driven Driver)
variable {Q : Type} {u : Driver Q} {m : Nat → Row}

/-- An unassisted row realizing the pin and its eastern neighbor at
a high admission already differs on the western side one tick earlier. -/
theorem opening (g : Driven u m) {t : Nat} (a : u.extra m (t+1)=true)
    (y : Row) (b : step y (-1)=m (t+1) (-1)) (c : step y 0=m (t+1) 0) :
    y (-2)≠m t (-2) ∨ y (-1)≠m t (-1) := by
  have e := (g.changed t (-1)).mpr ⟨rfl,a⟩
  obtain ⟨i,j⟩ := eastLow g a
  have l : step y (-1)=xor (y (-2)) (y (-1)) := sealed y (-1) (c.trans j)
  have r : step (m t) (-1)=xor (m t (-2)) (m t (-1)) := sealed _ _ i
  by_cases h : y (-2)=m t (-2)
  · right
    intro d
    rw [←b,l,r,h,d] at e
    exact e rfl
  exact Or.inl h

theorem pulseExists (u : Driver Q) :
    ∃j, u.preload j=true := by
  have p : 0<(Triad.beginAt u.s).length := by
    rw [Triad.beginAt,Triad.encoded,List.length_map]
    exact List.length_pos_iff.mpr (Counter.input_ne _)
  obtain ⟨a,r⟩ : ∃a,(Triad.beginAt u.s)[0]?=some a :=
    ⟨_,List.getElem?_eq_getElem p⟩

  have e : (Pitch.start u.c u.s)[u.c.pos a]?=some (some a) := by
    rw [Pitch.start,Pitch.hit u.c.bound]
    exact ⟨0,by rw [List.getElem?_map,r];rfl,by simp⟩
  refine ⟨u.N+u.c.pos a,?_⟩
  rw [Driver.preload,decide_eq_true (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    Driver.initial,e]
  rfl

theorem extraExists (u : Driver Q) (m : Nat → Row) : ∃t,u.extra m (t+1)=true := by
  obtain ⟨j,e⟩ := pulseExists u
  have a : 0<j := by
    cases j with
    | zero => rw [Toll.Station.low] at e;contradiction
    | succ j => omega
  have b := Nat.mul_pos (show 0<period by unfold period;decide) (Nat.mul_pos u.pos a)
  exact ⟨period*(u.D*j)-1,by
    rw [Nat.sub_add_cancel b,Driver.extra,Bool.or_eq_true]
    exact Or.inr ((Toll.Station.initialMask_iff _ u.pos _ _).mpr ⟨j,rfl,e⟩)⟩


end Rule30.Penta.Mirror
