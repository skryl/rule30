import Rule30.BobbinRelayRailTwentyThreeStrikeInput
import Rule30.BobbinRelayRailTwentyThreeStrikeRead

/-! A first contact must alter a physical write for at least one choice of the operand. Holding the earlier tiles fixed, it either changes both primary outputs or changes exactly one neighboring output across the two choices. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {a b : Data} {i k t : Nat}

def offset (k : Nat) (a : Data) (i t : Nat) (d : Int) :=
  delta (active k a) (idle a) i (t+1) d

theorem agreement (k t : Nat) (h : ∀j<i,a j=b j) :
    event (active k a) a i t=event (active k b) b i t := by
  unfold event
  rw [independent t (activated k h),independent t (sameEast h)]

theorem Contact.action (q : Contact (active k a) a i t)
    (h : ∀j<i,a j=b j) (f : b i= !a i) :
    offset k a i t 0=offset k b i t 0 ∧
    (offset k a i t (-1) ^^ offset k b i t (-1))=(event (active k a) a i t).2 ∧
    (offset k a i t 0=true ∨ offset k a i t (-1)≠offset k b i t (-1)) := by
  have u := q.gate (same k a)
  have v := (q.change h).gate (same k b)
  unfold offset
  rw [u.1,u.2,v.1,v.2,q.flip h f,←agreement k t h]
  exact (show ∀p : Bool × Bool,∀z : Bool,p≠(false,false) →
    p.1=p.1 ∧ ((p.2 && !z) ^^ (p.2 && !!z))=p.2 ∧
      (p.1=true ∨ (p.2 && !z)≠(p.2 && !!z)) by
    rintro ⟨x,y⟩;revert x y;decide) _ _ q.nonempty

theorem pair (k : Nat) (h : ∀j<i,a j=b j) (f : b i= !a i) :
    ∃t,Visit k a i t ∧ Visit k b i t ∧
      ((offset k a i t 0=true ∧ offset k b i t 0=true) ∨
       offset k a i t (-1)≠offset k b i t (-1)) := by
  obtain ⟨t,_,_,q⟩ := first k a i
  obtain ⟨e,_,w⟩ := q.action h f
  refine ⟨t,q.visit,(q.change h).visit,?_⟩
  exact w.imp_left (fun p => ⟨p,e.symm.trans p⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
