import Rule30.PentaTollEastStrikeGridFifoStem

/-! A table-free, one-bit receiver when the data reside to the west
of a fixed blank ray. The address is linear in time except on a fixed
residue class, when it visits the physical register. The jumps in
position are unbounded. No orbit history is used. -/
namespace Rule30.TrackLyric.Leap
open Penta.Toll.East.StrikeGrid.Fifo
set_option Elab.async false
set_option maxHeartbeats 800000

def clear (x : Row) (edge : Int) := ∀j,edge≤j → x j=false

def path (edge pin : Int) (rate phase t : Nat) :=
  if t%rate=phase then pin else edge+t

theorem ahead {x : Row} {edge : Int} (e : clear x edge) (t : Nat)
    (j : Int) (l : edge+t≤j) : run x t j=false := by
  induction t generalizing j with
  | zero => exact e j (by omega)
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem clock {x : Row} {edge : Int} (e : clear x edge) (pin : Int) (rate phase t : Nat) :
    run x t (path edge pin rate phase t)=true ↔ t%rate=phase ∧ run x t pin=true := by
  unfold path
  split
  · rename_i h
    simp [h]
  rename_i h
  simp [h,ahead e t (edge+t) (Int.le_refl _)]

/-- The entire path consists of one low-bit mask, a comparison and
one of two addresses. The observer accepts a single raw high. -/
def site := path 8 (-8) 524288 69556

theorem pin {x : Row} (e : clear x 8) (t : Nat) :
    run x t (site t)=true ↔ ∃k : Nat,t=524288*k+69556 ∧ run (run x (524288*k)) 69556 (-8)=true := by
  rw [site,clock e]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨t/524288,by omega,by rwa [←run_add,show 524288*(t/524288)+69556=t by omega]⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨by omega,by rwa [run_add]⟩

theorem stem (p : List Bool) (b : Bool) (t : Nat) :
    run ((Stem.install p b).row []) t (site t)=true ↔
      b=false ∧ ∃n : Nat,t=524288*(p.length+n)+593844 := by
  have e : clear ((Stem.install p b).row []) 8 := by
    intro j l
    rw [Stem.east _ _ _ _ l]
    simp
  rw [pin e]
  constructor
  · rintro ⟨k,rfl,h⟩
    rw [(Stem.registers p b [] k).2.2,←Stem.empty,Stem.report,decide_eq_true_eq] at h
    exact ⟨h.1,k-p.length-1,by omega⟩
  rintro ⟨rfl,n,rfl⟩
  refine ⟨p.length+n+1,by omega,?_⟩
  rw [(Stem.registers p false [] _).2.2,←Stem.empty,Stem.report,decide_eq_true_eq]
  exact ⟨rfl,by omega⟩

end Rule30.TrackLyric.Leap
