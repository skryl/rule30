import Rule30.PentaTollSparse

/-! The Toll synchronizer needs only two kinds of short observations
per turn. This variant of the Screen argument permits a mixture of
ordinary and open turns and makes no assumption about the film
between these windows. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rule30.Two.Feedback.Five (State)
open Rotor.Front.Pair.Compass (stock bit)
set_option Elab.async false

structure Trace (m : Film) (v : Nat → State) : Prop where
  blank : ∀k {t},325≤t → t≤905 → m (depart k+t) (-5590)=false
  hears : ∀k u,u≤52117 → m (anchor k+u) (-5590)=beat (label (seat (v k))) u

variable {k t : Nat} {m : Film} {v : Nat → State}

theorem Trace.excluded (h : Trace m v) (e : sparse m t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let d := anchor k-t
  have q : t+d=anchor k := by unfold d;omega
  by_cases b : d<101
  · have w := sync 1 (202-d) (by
      intro j
      rw [←e.1 j,show t+(319+j.val)=anchor k+(319+j.val-d) by omega,
        h.hears _ _ (by omega),beat,beat,if_neg (by omega),if_neg (by omega),stock,stock]
      exact bit.same (by omega))
    omega
  let j : Fin 31 := ⟨(d-101)/570,by omega⟩
  have r : j.val=(d-101)/570 := rfl
  have u := (highs j).1
  let z := 965+probe j-d
  have o : 325≤z ∧ z≤905 := by unfold z probe;omega
  have p := h.blank k o.1 o.2
  rw [show depart k+z=t+probe j by unfold anchor at q;unfold depart z;omega,e.2] at p
  contradiction

theorem Trace.sparseOnly (h : Trace m v) (e : sparse m t) :
    ∃k,t=anchor k ∧ v k=2 := by
  have l : 11235≤t := by
    apply Decidable.byContradiction
    intro q
    exact h.excluded e (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
  let k := (t-11235)/period
  have a : anchor k≤t ∧ t<anchor (k+1) := by unfold k anchor period;omega
  have b : t≤anchor k+51791 := by
    apply Decidable.byContradiction
    intro q
    exact h.excluded e a.2 (by unfold anchor period at *;omega)
  have w := sync (label (seat (v k))) (t-anchor k) (by
    intro j
    rw [←h.hears _ _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.1]
    exact e.1 j)
  exact ⟨k,by omega,(alarm _).mp (distinct _ _ w.2)⟩

theorem Trace.vertical (h : Trace m v) (t : Nat) :
    matchAt m t ↔ ∃k,t=anchor k ∧ v k=2 := by
  refine ⟨fun e => h.sparseOnly e.sparse,?_⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [h.hears _ _ (by omega),e]
  rfl

theorem Trace.taps (h : Trace m v) (t : Nat) :
    sparse m t ↔ ∃k,t=anchor k ∧ v k=2 :=
  ⟨h.sparseOnly,fun e => ((h.vertical t).mpr e).sparse⟩

end Rule30.Penta.Toll.Swift.Port
