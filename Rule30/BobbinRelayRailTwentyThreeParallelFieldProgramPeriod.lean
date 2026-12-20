import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramRun
import Rule30.BobbinRelayRailTwinStageRenewPeriod

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A recurring command block yields an ultimately periodic initial
row. It suffices to reach the end of one legal pass through that
block. The proof uses equality of complete unread suffixes at the
two boundaries, without assuming that the registers recur.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable (f : Program)

theorem increasing {a b : Nat} (l : a≤b) :
    ray f a+(b-a)≤ray f b ∧ time f a≤time f b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,ray,time]
    have t := (f (a+d)).span
    omega

theorem periodic (c : Bool) (j r : Nat) (hr : j<r)
    (e : ∀i,f (r+i)=f (j+i)) (l : Valid f c r) :
    ∃ b p,0<p ∧ b+p≤16+2^(ray f r+2*time f r) ∧ ∀d,Repeats (input f d) b p := by
  obtain ⟨rw0,tw0⟩ := increasing f (Nat.le_of_lt hr)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : ray f j≤ray f r)
  have a := (position f c r l).2
  rw [hk,same e,←(position f c j (fun i hi => l i (by omega))).2] at a
  obtain ⟨b,p,pos,bnd,t⟩ := Renew.periodic tw0 (show 0<k by omega) a
  rw [←hk] at bnd
  refine ⟨16+b,p,pos,by omega,?_⟩
  intro d i hi
  have y := t i (by omega)
  simp only [input,Rec.concat,if_neg (show ¬i<16 by omega),if_neg (show ¬i+p<16 by omega)] at y ⊢
  exact y

theorem recurring (c : Bool) (j r : Nat) (hr : j<r)
    (e : ∀i,f (r+i)=f (j+i)) (l : Valid f c r) :
    ∃b p,0<p ∧ ∀d, (∀i : Int, 0<i → row (input f d) i=false) ∧
      ∀i : Int,i≤ -↑(b:Nat) → row (input f d) (i-↑(p:Nat))=row (input f c) i := by
  obtain ⟨b,p,pos,_,t⟩ := periodic f c j r hr e l
  refine ⟨b+16,p,pos,?_⟩
  intro d
  constructor
  · exact fun _ h => if_pos h
  intro i hi
  rw [RingScan.row,RingScan.row,if_neg (by omega),if_neg (by omega),
    show (-(i-↑p)).toNat=(-i).toNat+p by omega,t d _ (by omega)]
  simp only [input,Rec.concat,if_neg (show ¬(-i).toNat<16 by omega)]

end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
