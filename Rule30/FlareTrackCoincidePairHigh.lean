import Rule30.FlareTrackCoincidePair

/-! Autonomous Rule 30 copies the required taps of X(00) or X(01) through the first firing. Only one input site changes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Pair

def seed (b : Bool) := if b then 0x10ee90d else 0x10eed0d

/-- Input changes one bit at station + 10. -/
theorem literal (m : Nat) (j : Int) :
    board m (seed false) j ≠ board m (seed true) j ↔ j=siteAt m+10 := by
  rw [board,board]
  split
  · simp;omega
  have d : seed false=seed true ^^^ 2^10 := by decide
  rw [d,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : j=siteAt m+10
  · rw [show (j-siteAt m).toNat=10 by omega]
    simp [h]
  rw [decide_eq_false (by omega)]
  simp [h]

private theorem frontBit (z : CTS.Config q) (j : Nat) : front z j=true ↔ High z j := by
  rw [front,High]
  cases (iterateSource CTS.next z j).tape.head? <;> simp

private theorem identified (m : Nat) (z : CTS.Config q) (i : Nat)
    (e : value x m=three z i) : fits m z x (some i) := by
  rw [fits,←frontBit,←frontBit,←frontBit]
  have q : ∀a b c d e f : Bool,a.toNat+2*b.toNat+4*c.toNat=d.toNat+2*e.toNat+4*f.toNat →
      (a=true ↔ d=true) ∧ (b=true ↔ e=true) ∧ (c=true ↔ f=true) := by decide +kernel
  exact q _ _ _ _ _ _ e

private theorem spacer (m : Nat) (z : CTS.Config q)
    (e : value x m%2=0) : fits m z x none := by
  rw [fits]
  rw [value] at e
  cases h : left x m
  · rfl
  rw [h,Bool.toNat_true] at e
  omega

def ok (b : Bool) (j : Nat) : Bool :=
  match slots j with
  | none => measured (seed b) j%2==0
  | some i => decide (i<7) && measured (seed b) j==(letters b)[i]?.getD 0

set_option maxRecDepth 6000 in
private theorem trace : ∀ b : Bool,ready.testBit (seed b%65536)=true ∧
    (∀j : Fin 10,ok b j.val=true) ∧
    (∀j : Fin 9,measured (seed b) j.val≠7) ∧ measured (seed b) 9=7 ∧
    ready.testBit (source (seed b) 10%65536)=false := by decide +kernel

theorem deliveredPair (m : Nat) (P : Word) (b : Bool) :
    delivery (board m (seed b)) m (start P b) slots := by
  obtain ⟨g,a,u,_,q⟩ := trace b
  have f : ∀j<9,measured (seed b) j≠7 := fun j l => u ⟨j,l⟩
  refine ⟨installed m _ g,covers,fun j o => ?_⟩
  have d : j<10 := by
    apply Nat.lt_of_not_le
    intro h
    obtain ⟨r,v⟩ := standing g f m
    have v' := path r v (by decide : 11≤11)
    rw [←run_add] at v'
    have e := (o 10 (by omega)).2
    rw [Rounds.packed v'] at e
    exact Bool.false_ne_true (q.symm.trans e)
  have y := a ⟨j,d⟩
  change ok b j=true at y
  rw [ok] at y
  have e := record (i:=j) g (fun i hi => f i (by omega)) m
  cases s : slots j with
  | none =>
    rw [s,beq_iff_eq] at y
    exact spacer m _ (by rw [e,y])
  | some i =>
    rw [s,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at y
    exact identified m _ i (by rw [e,values P b i y.1,y.2])

theorem physicalPair (m : Nat) (P : Word) (b : Bool) :
    delivery (board m (seed b)) m (start P b) slots ∧
    Ends (start P b) 80 ∧
    Column.initialPair (board m (seed b)) (346+286*m) ∧
    Column.Heartbeat.breaks (board m (seed b)) (347+286*m) := by
  obtain ⟨g,_,u,v,_⟩ := trace b
  exact ⟨deliveredPair m P b,exhausted P b,
    observed g (fun j h => u ⟨j,h⟩) v m⟩

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
