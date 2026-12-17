import Rule30.BobbinCrossingGates

/-! A later stationary alarm reads through an earlier scheduled queue head on the same orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

theorem machine (n : Nat) (a b : Bool) :
    let z := (encoding n).row [a,b]
    let c := CTS.initial source (Pin.input a b)
    (simulation n).Rel c z ∧
    (alarm.eventually z ↔ Halts CTS.next CTS.halted c) ∧
    (alarm.eventually z ↔ (a && b)=false) ∧
    ((a && b)=false → (∀ j,line source (Pin.input a b) j=[] ↔ Pin.stop a b≤j) ∧
      parse n a b (Pin.stop a b) (now n a b (Pin.stop a b)) (Pin.stop a b) [] ∧
      Pin.time a b (Pin.stop a b)<due n ∧ reports (run z) (due n)) ∧
    ((a && b)=true → (∀ t,¬alarm.fires (run z t)) ∧ Pops.Growing (Pin.input a b)) := by
  dsimp only
  refine ⟨begins n a b,?_⟩
  rw [installed]
  obtain ⟨u,v,w⟩ := decision n a b
  refine ⟨u.trans (Pin.exact a b).symm,u,?_,?_⟩
  · intro h
    have l := (Pin.ending h).1
    exact ⟨Pin.exhaustion h,(unique n _ _ l _ _).mpr
      ⟨rfl,((Pin.exhaustion h _).mpr (Nat.le_refl _)).symm⟩,within _ l h,v h⟩
  intro h
  refine ⟨w h,?_⟩
  rw [Bool.and_eq_true] at h
  obtain ⟨rfl,rfl⟩ := h
  exact Pin.grows

theorem reread (n : Nat) (l : m≤laps n) :
    let q := beat m
    real n true true q (site n q)=true ∧
    (∀ t,beat 0≤t → t≤q → trial n true true t q (site n q)=false ∧
      reports (trial n true true t) (due n)) ∧
    reports (trial n true true q) (due n) := by
  have g := (contacts n true true m).2.2
  have e : beat m≤due n := by unfold beat early due opening;omega
  refine ⟨g,?_,firstAfter e⟩
  intro t _ u
  have p := Bool.eq_not_of_ne (ray (n:=n) (a:=true) (b:=true) u).1
  rw [g] at p
  exact ⟨p,firstAfter (Nat.le_trans u e)⟩

/-- The delay is fixed before the run. A single preparation can keep the same
physical bit effective beyond any assigned launch on the growing input. -/
theorem late (i L : Nat) :
    ∃ n m,L≤m ∧ Pin.time true true i<beat m ∧ beat m<due n ∧
    parse n true true i (now n true true i) i (Pin.tape i) ∧
    real n true true (beat m) (site n (beat m))=true ∧
    trial n true true (beat 0) (beat m) (site n (beat m))=false ∧
    reports (trial n true true (beat m)) (due n) := by
  let k := L+Pin.time true true i
  obtain ⟨u,v,w⟩ := reread k (m:=k) (by unfold laps;omega)
  refine ⟨k,k,by unfold k;omega,?_,?_,
    (unique _ _ _ (Pin.forever _) _ _).mpr ⟨rfl,rfl⟩,u,(v _ (Nat.le_refl _) ?_).1,w⟩
  · unfold beat early k;omega
  · unfold beat early due opening laps;omega
  unfold beat early;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
