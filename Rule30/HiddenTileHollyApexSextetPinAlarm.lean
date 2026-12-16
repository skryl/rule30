import Rule30.HiddenTileHollyApexSextetPin

/-! A reusable one-bit receiver. The ordinary six-input orbit
supplies the cell itself. A separate diagnostic replaces only
that live bit and proves the exact outcome in either direction. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet.Pin
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
set_option maxRecDepth 6000

variable {x : Row} {i : Context} {b : Bool}

def pulse (k : Nat) := 569+period*k
def active (b : Bool) := Lift.arrive (phase b)
def visits (b : Bool) := Stream.state program (active b)

theorem enters (g : armed x i b) :
    Ready (run x 569) (Stream.tape program 0) (active b) := by
  have z := Lift.landed (transfer g)
  have e : view (run (view (run (view x 235) 126) (-65)) 443) (-170)=run x 569 := by
    funext j
    rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,view,view,view,
      show (235:Int)+(-65+(-170+j))=j by omega]
  rw [e] at z
  exact z

theorem held (p : Bool) (k : Nat) : visits p k=5 ↔ p=true := by
  induction k with
  | zero => cases p <;> decide
  | succ k ih =>
    change Bridge.station cycleCmd (visits p k)=5 ↔ p=true
    rw [(by decide +kernel : ∀j : Nibble,Bridge.station cycleCmd j=5 ↔ j=5),ih]

theorem raw (g : armed x i b) (k : Nat) :
    run x (pulse k+2115) sensor=b := by
  have z := Beacon.Long.frame (enters g) fits k
  rw [Sextet.clock,←run_add] at z
  obtain ⟨d,h,_,_,p⟩ := z
  rw [pulse,run_add,p _ (by unfold Beacon.Long.length at h;omega)]
  apply Bool.eq_iff_iff.mpr
  rw [(by decide +kernel : ∀j : Nibble,Fixed.tone j 2115=true ↔ j=5)]
  exact held b k

theorem signal (g : armed x i b) (t : Nat) :
    alarm x t ↔ (∃k,t=pulse k+2109) ∧ b=true := by
  by_cases a : 569≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [alarm,Beacon.Long.shift,Beacon.Long.stream (enters g) fits,←exists_and_right]
    apply exists_congr
    intro k
    rw [Sextet.clock,pulse,Nat.add_assoc,Nat.add_left_cancel_iff]
    exact and_congr_right (fun _ => held b k)
  apply iff_of_false
  · intro h
    have z := (Beacon.Long.frame (enters g) fits 0).blank
    rw [Sextet.clock,Nat.mul_zero,run] at z
    exact Beacon.Long.gap h (Nat.lt_of_not_le a) (by omega) z
  rintro ⟨⟨k,e⟩,_⟩
  unfold pulse at e
  omega

theorem autonomous (r : Row) (v : Six) (k : Nat) :
    run (board r v) (arrival k+2115) sensor=run (board r v) 1282 245 ∧
    (run (board r v) 1282 245=true ↔ ∃t,atPop v t=[]) := by
  refine ⟨?_,actual _ _⟩
  rw [observed,(ready r v).1]
  exact (site (generated r v)).symm

theorem intervention (r : Row) (v : Six) (p : Bool) :
    let x := snapshot r v
    let z := set x p
    z 245=p ∧ (∀j,j≠245 → z j=x j) ∧
    (∀k,run z (pulse k+2115) sensor=p) ∧
    (∀t,alarm z t ↔ (∃k,t=pulse k+2109) ∧ p=true) := by
  have g := oneSite (generated r v) p
  exact ⟨site g,fun _ e => if_neg e,raw g,signal g⟩

theorem toggle (r : Row) (v : Six) (k : Nat) :
    let x := snapshot r v
    let z := set x (!x 245)
    run z (pulse k+2115) sensor=(!run x (pulse k+2115) sensor) ∧
    (alarm z (pulse k+2109) ↔ ¬alarm x (pulse k+2109)) := by
  let x := snapshot r v
  have g := generated r v
  have h := oneSite g (!x 245)
  dsimp only
  rw [raw h,raw g,signal h,signal g,show x 245=marked v from site g]
  have e : ∃j,pulse k+2109=pulse j+2109 := ⟨k,rfl⟩
  rw [and_iff_right e,and_iff_right e]
  simp

end Rule30.TagRelay.Apex.Bank.Sextet.Pin
