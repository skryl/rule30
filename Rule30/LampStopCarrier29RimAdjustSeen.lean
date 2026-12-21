import Rule30.LampStopCarrier29RimAdjustSite

/-! With a factor-140 input coding, the first signal occurs at offset 0 or
12 according to the generated carry. Its raw bit is the original low operand.
Later ticks are not needed to identify either bit. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust
open Output (shift)
open Rearm (West)

def distance (T : Nat) := Back.guard (T+57)+1+(136+43*T+139*Back.guard (T+57))%140
def scale (T : Nat) := (T+5569+223*distance T)/70
def deadline (T k : Nat) (d b : Bool) :=
  T+5567+223*distance T+223*scale T+16994*k+281*(d && b).toNat
def target (x : Row) (n T : Nat) := shift x (n+7789+293*distance T)

theorem alignment (T : Nat) :
    Back.guard (T+57)<distance T ∧ distance T≤Back.guard (T+57)+140 ∧
    T+5569+223*distance T=70*scale T ∧ (distance T+scale T)%2=1 := by
  unfold scale distance
  refine ⟨by omega,by omega,?_,?_⟩ <;> omega

theorem digits140 (k : Nat) (d b : Bool) :
    high d (140*k+b.toNat)=70*k+(d && b).toNat ∧ low d (140*k+b.toNat)=(!d && b) := by
  have h : odd (140*k+b.toNat)=b := by
    cases b <;> simp [odd,show (140*k)%2=0 by omega,show (140*k+1)%2=1 by omega]
  unfold high low
  rw [h,show (140*k+b.toNat)/2=70*k by cases b <;> simp <;> omega]
  exact ⟨rfl,rfl⟩

variable {x : Row} {n k T : Nat} {d b : Bool}

theorem stock (s : West x n=field 1) : Stock x n 1 := by
  intro j i l
  change i<293 at l
  rw [Nat.add_assoc]
  change West x n (293*j+i)=_
  rw [s,field,show (293*j+i)/293=j by omega,show (293*j+i)%293=i by omega]

theorem listen (w : Wave (frame x T) (n+7789) 1
    (5567+58*high d (140*k+b.toNat)) (low d (140*k+b.toNat)))
    (s : West (frame x T) (n+7789)=field 1) :
    Sighting (target x n T) (deadline T k d b) (12*(d && b).toNat) b := by
  have z := digits140 k d b
  obtain ⟨l,_,e,f⟩ := alignment T
  rw [z.1,z.2,show 5567=57+5510 by decide,Nat.add_assoc 57] at w
  obtain ⟨c,g⟩ := moved (stock s) w l
  have h := first (j:=scale T+58*k+(d && b).toNat) (d:=12*(d && b).toNat)
    c g (by cases d <;> cases b <;> decide) (by omega)
  have v : (!(((!d && b) ^^ odd (distance T)) ^^ odd (scale T+58*k+(d && b).toNat)))=b := by
    by_cases r : distance T%2=1
    · have y : scale T%2=0 := by omega
      cases d <;> cases b <;> simp [odd,r,show (scale T+58*k)%2=0 by omega,
        show (scale T+58*k+1)%2=1 by omega]
    have y : scale T%2=1 := by omega
    cases d <;> cases b <;> simp [odd,r,show (scale T+58*k)%2=1 by omega,
      show (scale T+58*k+1)%2=0 by omega]
  rw [v,show T+57+(5510+58*(70*k+(d && b).toNat))+223*distance T+
         223*(scale T+58*k+(d && b).toNat)=deadline T k d b by unfold deadline;omega] at h
  exact h

end Adjust
end Rule30.LampStop.Carrier29.Rim
