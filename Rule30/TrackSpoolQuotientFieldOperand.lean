import Rule30.TrackSpoolQuotientFieldPulse

/-!
Both launches have an early low at every address before the signal
clock. Once the dyadic departure reaches this address, the same
physical cell on that ray is its operand, independent of pulse type.
-/
namespace Rule30.TrackSpool.Quotient.Field
open Grid.Revisit.PhaseCounter.Wheel.Hold (Held ready)
open HiddenFollow.Phase (body)
open HiddenFollow.Phase.Tap (Supply plane)
open HiddenTile.Fir (view)
open Plan.Packed (join ones ones_bit)
open Packet (Has)
open Ruler (frame)

def early (b : Bool) (t : Nat) :=
  if b then join 1 1194 (body true (30+t+13)) (body true (30+t))
  else ((route false).after t).word

def zeroMask (t : Nat) := ((early false t ||| early true t) ^^^ ones 2388) &&& ones 2388
def earlyLog : Nat → Nat
  | 0 => 0
  | t+1 => earlyLog t ||| zeroMask t

set_option exponentiation.threshold 2600 in
theorem early_covered : earlyLog 8=ones 2388 := by decide +kernel
set_option exponentiation.threshold 2600 in
theorem early_width : ∀t : Fin 8,2388≤((route false).after t.val).width :=
  by decide +kernel

theorem match_low (i t : Nat) (h : (earlyLog t).testBit i=true) :
    ∃k,k<t ∧ (zeroMask k).testBit i=true := by
  induction t with
  | zero => simp [earlyLog] at h
  | succ t ih =>
    rw [earlyLog,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|a
    · obtain ⟨k,l,u⟩ := ih a
      exact ⟨k,by omega,u⟩
    exact ⟨t,by omega,a⟩

def operand (i : Nat) := Odometer.first (fun t => (zeroMask t).testBit i) 7

theorem operand_low (i : Nat) (h : i<2388) (b : Bool) :
    operand i<8 ∧ (early b (operand i)).testBit i=false := by
  have a : (earlyLog 8).testBit i=true := by rw [early_covered,ones_bit,decide_eq_true h]
  obtain ⟨k,l,u⟩ := match_low i 8 a
  obtain ⟨p,r⟩ := pick (v:=fun t => (zeroMask t).testBit i) u (show k≤7 by omega)
  change operand i≤k at p
  change (zeroMask (operand i)).testBit i=true at r
  rw [zeroMask,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,ones_bit,
    decide_eq_true h,Bool.and_true,Bool.xor_true,Bool.not_eq_true',Bool.or_eq_false_iff] at r
  refine ⟨by omega,?_⟩
  cases b
  · exact r.1
  exact r.2

variable {x : Row} {j : Int} {b : Bool}

theorem before (h : Held x j (mark b)) (t : Nat) (l : t<8) :
    Has (frame (view x (j-2388)) t) 0 2388 (early b t) := by
  cases b with
  | false =>
    have p := Path.visible (verified false) (TagRelay.Sixteen.Ending.begin (entry h))
      (show t≤1788-delay false by unfold delay;simp;omega)
    rw [show delay false=0 by rfl,Ruler.origin] at p
    exact fun i a => p _ (Nat.lt_of_lt_of_le a (early_width ⟨t,l⟩))
  | true =>
    have u : Supply x j 30 := fun n => ((ready j 30) n).congr (fun r g => (h.2 r g).symm)
    have z : Supply (frame x t) j (30+t) :=
      u.wait (fun k a => h.1.1 k (Nat.lt_trans a l)) rfl
    let y := frame x t
    have f : Has (view y (j-2388)) 0 1194 (body true (30+t+13)) := by
      intro i a
      rw [view,Int.zero_add,show j-2388+↑i=j-↑(1194:Nat)-↑(1194:Nat)+↑i by omega]
      exact (z.tail.head i a).symm
    have g : Has (view y (j-2388)) (0+↑(1194:Nat)) 1194 (body true (30+t)) := by
      intro i a
      rw [view,show j-2388+(0+↑(1194:Nat)+↑i)=j-↑(1194:Nat)+↑i by omega]
      exact (z.head i a).symm
    rw [plane]
    exact f.append g

theorem raw (h : Held x j (mark b)) (i : Nat) (l : i<2388) :
    frame x (operand i) (j-2388+↑i)=false := by
  obtain ⟨k,p⟩ := operand_low i l b
  have w := before h _ k i l
  rw [plane,view,Int.zero_add,p] at w
  exact w.symm

end Rule30.TrackSpool.Quotient.Field
