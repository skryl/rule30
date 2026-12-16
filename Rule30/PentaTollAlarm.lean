import Rule30.PentaTollSparse

/-! No strobe required. The first possible vertical word has a
start so close to the beginning that an earlier word would overlap
the same launch. The argument then repeats between all launches. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rule30.Two.Feedback.Five (State)
set_option Elab.async false
variable {x : Row} {p : Program} {s v : Nat → State} {n t k : Nat} {m : Film}

theorem Screen.sparseOnly (h : Screen m v) (e : sparse m t) :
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

theorem Screen.vertical (h : Screen m v) (t : Nat) :
    matchAt m t ↔ ∃k,t=anchor k ∧ v k=2 := by
  refine ⟨fun e => h.sparseOnly e.sparse,?_⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [h.hears _ _ (by omega),e]
  rfl

theorem Screen.taps (h : Screen m v) (t : Nat) :
    sparse m t ↔ ∃k,t=anchor k ∧ v k=2 :=
  ⟨h.sparseOnly,fun e => ((h.vertical t).mpr e).sparse⟩

theorem follows (e : plate.fires (m t)) (g : ∀u,u<18080 → m (t+u)=run (m t) u) :
    matchAt m t := by
  have q : plate.fires (run (m t) 0) := e
  have b := (fixedWord ..).mpr (confirmed ((shifted ..).mp q))
  intro u l
  rw [g u l]
  simpa only [Nat.zero_add] using b _ l

theorem Ready.vertical (h : Ready x p n (s 0)) (g : Runs p n s) (t : Nat) :
    heard x t ↔ ∃k,t=anchor k ∧ s (k+1)=2 := (h.screen g).vertical t

theorem Ready.pulse (h : Ready x p n (s 0)) (g : Runs p n s) (k : Nat) :
    run x (mark k) (-5590)=decide (s (k+1)≠2) := (h.screen g).pulse k

theorem Ready.spatial (h : Ready x p n (s 0)) (g : Runs p n s) (t : Nat) :
    plate.fires (run x t) ↔ ∃k,t=anchor k ∧ s (k+1)=2 := by
  refine ⟨fun e => (h.vertical g t).mp ((fixedWord ..).mpr (confirmed ((shifted ..).mp e))),?_⟩
  rintro ⟨k,rfl,e⟩
  exact (h.screen g).shows e

end Rule30.Penta.Toll
