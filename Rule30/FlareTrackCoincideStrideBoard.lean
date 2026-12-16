import Rule30.FlareTrackCoincideStrideTrial
import Rule30.FlareTrackCoincideReplay

/-! A literal one-bit input selects two distinct arrest dates. Both boards use one common payload schedule without further intervention. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Trial

def seed (b : Bool) := if b then 0xf161520d else 0xf161420d
def caught (b : Bool) := if b then 24 else 5

theorem literal (m : Nat) (j : Int) :
    board m (seed false) j ≠ board m (seed true) j ↔ j=siteAt m+12 := by
  rw [board,board]
  split
  · simp;omega
  have d : seed false=seed true ^^^ 2^12 := by decide
  rw [d,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : j=siteAt m+12
  · rw [show (j-siteAt m).toNat=12 by omega]
    simp [h]
  rw [decide_eq_false (by omega)]
  simp [h]

theorem inputBit (m : Nat) (b : Bool) : board m (seed b) (siteAt m+12)=b := by
  rw [board,if_neg (by omega),show (siteAt m+12-siteAt m).toNat=12 by omega]
  cases b <;> decide

def slots (j : Nat) : Option Nat :=
  if j≥25 then some (j-17) else
  match j with
  | 5 => some 0
  | 6 => some 1
  | 8 => some 2
  | 10 => some 3
  | 11 => some 4
  | 16 => some 5
  | 18 => some 6
  | 24 => some 7
  | _ => none

theorem covers (i : Nat) : ∃j,slots j=some i := by
  by_cases b : i<8
  · have h : ∀i : Fin 8,slots (([5,6,8,10,11,16,18,24]:List Nat)[i.val]?.getD 0)=some i.val := by decide +kernel
    exact ⟨_,h ⟨i,b⟩⟩
  exact ⟨i+17,by unfold slots;rw [if_pos (by omega),Nat.add_sub_cancel]⟩

private theorem identified (m : Nat) (b : Bool) (i : Nat)
    (e : value x m=code b i) : Strobe.frame m payload (input b) x (some i) := by
  rw [Strobe.frame,request]
  change (_ ↔ High (start b) _) ∧ (_ ↔ High (start b) _) ∧ (_ ↔ High (start b) _)
  rw [←frontBit,←frontBit,←frontBit]
  have q : ∀a b c d e f : Bool,a.toNat+2*b.toNat+4*c.toNat=d.toNat+2*e.toNat+4*f.toNat →
      (a=true ↔ d=true) ∧ (b=true ↔ e=true) ∧ (c=true ↔ f=true) := by decide +kernel
  exact q _ _ _ _ _ _ e

private theorem spacer (m : Nat) (b : Bool)
    (e : value x m%2=0) : Strobe.frame m payload (input b) x none := by
  rw [Strobe.frame]
  rw [value] at e
  cases h : left x m
  · rfl
  rw [h,Bool.toNat_true] at e
  omega

def ok (b : Bool) (j : Nat) : Bool :=
  match slots j with
  | none => measured (seed b) j%2==0
  | some i => decide (i≤index b) && measured (seed b) j==(digits b)[i]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem trace : ∀ b : Bool,ready.testBit (seed b%65536)=true ∧
    (∀j : Fin (caught b+1),ok b j.val=true) ∧
    (∀j : Fin (caught b),measured (seed b) j.val≠7) ∧ measured (seed b) (caught b)=7 ∧
    ready.testBit (source (seed b) (caught b+1)%65536)=false := by decide +kernel

theorem relay (m : Nat) (b : Bool) :
    Strobe.relay (board m (seed b)) m payload (input b) slots := by
  obtain ⟨g,a,u,_,q⟩ := trace b
  have f : ∀j<caught b,measured (seed b) j≠7 := fun j l => u ⟨j,l⟩
  refine ⟨installed m _ g,covers,fun j o => ?_⟩
  have d : j<caught b+1 := by
    apply Nat.lt_of_not_le
    intro h
    obtain ⟨r,v⟩ := standing g f m
    have v' := path r v (by decide : 11≤11)
    rw [←run_add] at v'
    have e := (o (caught b+1) (by omega)).2
    rw [Nat.mul_succ,Rounds.packed v'] at e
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
    exact identified m _ i (by rw [e,values b i y.1,y.2])

theorem observedPair (m : Nat) (b : Bool) :
    Strobe.relay (board m (seed b)) m payload (input b) slots ∧
    Ends (start b) (endAt b) ∧
    Column.initialPair (board m (seed b)) (11*caught b+247+286*m) ∧
    Column.Heartbeat.breaks (board m (seed b)) (11*caught b+248+286*m) := by
  obtain ⟨g,_,u,v,_⟩ := trace b
  exact ⟨relay m b,stops b,observed g (fun j h => u ⟨j,h⟩) v m⟩

end Trial

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
