import Rule30.PentaTollEyeScreen

/-! Every-tick soundness, including all eastern admission
intervals. Neither detector sees a clock or a selection mask. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rotor.Front.Pair.Compass (stock)
set_option Elab.async false
variable {k t : Nat} {x : Row} {v : Nat → Rule30.Two.Feedback.Five.State}

theorem Watch.excluded (h : Watch x v) (e : sparse (run x) t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let d := anchor k-t
  have q : t+d=anchor k := by unfold d;omega
  by_cases b : d<101
  · have w := sync 1 (202-d) (by
      intro j
      rw [←e.1 j,show t+(319+j.val)=anchor k+(319+j.val-d) by omega,
        h.hears _ _ (by omega),beat,beat,if_neg (by omega),if_neg (by omega),stock,stock]
      exact Rotor.Front.Pair.Compass.bit.same (by omega))
    omega
  let j : Fin 31 := ⟨(d-101)/570,by omega⟩
  have r : j.val=(d-101)/570 := rfl
  have u := (highs j).1
  let z := 965+probe j-d
  have o : 325≤z ∧ z≤905 := by unfold z probe;omega
  have p := h.blank k o.1 o.2
  rw [show depart k+z=t+probe j by unfold anchor at q;unfold depart z;omega,e.2] at p
  contradiction

theorem Watch.sparseOnly (h : Watch x v) (e : sparse (run x) t) :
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

theorem Watch.vertical (h : Watch x v) (t : Nat) :
    matchAt (run x) t ↔ ∃k,t=anchor k ∧ v k=2 := by
  refine ⟨fun e => h.sparseOnly e.sparse,?_⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [h.hears _ _ (by omega),e]
  rfl

theorem Watch.taps (h : Watch x v) (t : Nat) :
    sparse (run x) t ↔ ∃k,t=anchor k ∧ v k=2 :=
  ⟨h.sparseOnly,fun e => ((h.vertical t).mpr e).sparse⟩

theorem Watch.spatial (h : Watch x v) (t : Nat) :
    plate.fires (run x t) ↔ ∃k,t=anchor k ∧ v k=2 := by
  refine ⟨fun e => (h.vertical t).mp ((fixedWord ..).mpr (confirmed ((shifted ..).mp e))),?_⟩
  rintro ⟨k,rfl,e⟩
  exact h.shows e

theorem Ready.watch {p : Program} {w : Values}
    (h : Ready x p 0 (data p w 0)) (g : Law x p w) : Watch x (sent p w) :=
  ⟨fun k => ⟨_,(h.advance g k).2.1⟩⟩

end Rule30.Penta.Toll.Eye
