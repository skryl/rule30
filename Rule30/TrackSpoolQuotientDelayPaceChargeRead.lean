import Rule30.TrackSpoolQuotientDelayPaceChargeRoute

/-!
The charged packet reaches a live cell holding the complemented next
digit of the quotient. It toggles twice on this ray. The second toggle
is driven by the packet and would not occur on the idle cycle.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open LampStop.Octave.Half (parity)
open Ruler (frame)
set_option maxHeartbeats 3000000

def Read (y : Row) (j : Int) (d : Bool) :=
  y (j-1)=(!d) ∧ frame y 1 (j-1)=d ∧ frame y 2 (j-1)=(!d) ∧
  frame y 1 j=true ∧
  ∀e : Bool,frame (put (frame y 1) j e) 1 (j-1)=(d ^^ e)

variable {x : Row} {j : Int} {q r : Nat} {b : Bool}

theorem Out.rail (h : Out x j q b) (l : r≤wait b) :
    frame x r (j-1)=Charge.rail (1088*(q%2)+r) := by
  induction r with
  | zero => rw [Ruler.origin];exact h.2
  | succ r ih =>
    rw [HiddenTile.advance,localRule,show j-1+1=j by omega,show j-1+2=j+1 by omega,
      ih (by omega),pairBit (h.1.1 r (by omega)),←Nat.add_assoc,move,
      show edge (1088*(q%2)+r)=edge r by
        rw [edge,edge,show (1088*(q%2)+r)%1088=r%1088 by omega]]

theorem Out.next (h : Out x j q b) :
    frame x (wait b) (j-1)=(!parity q) := by
  have l : q%2=(parity q).toNat := by
    unfold parity
    by_cases g : q%2=1
    · rw [decide_eq_true g,g];rfl
    rw [decide_eq_false g,Bool.toNat_false];omega
  rw [h.rail (Nat.le_refl _),l]
  exact (base.2.2 b (parity q)).1

theorem packet (w : Strip x j 8 62) (d : x (j-1)=(!b)) : Read x j b := by
  have e : frame x 1 (j-1)=b := by
    have c := w 0 (by decide)
    have p := w 1 (by decide)
    simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at c p
    rw [show (1:Nat)=0+1 by decide,HiddenTile.advance,Ruler.origin,localRule,
      show j-1+1=j by omega,show j-1+2=j+1 by omega,d,c,p]
    cases b <;> decide
  have w0 : Strip (frame x 0) j 8 62 := by rwa [Ruler.origin]
  have u : Strip (frame x 1) j 6 (HiddenTile.tick 62) := w0.next
  have a := u 0 (by decide)
  have l := u 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at a l
  change frame x 1 j=true at a
  change frame x 1 (j+1)=false at l
  refine ⟨d,e,?_,a,?_⟩
  · rw [show (2:Nat)=1+1 by decide,HiddenTile.advance,localRule,
      show j-1+1=j by omega,show j-1+2=j+1 by omega,e,a,l]
    cases b <;> decide
  intro f
  rw [show (1:Nat)=0+1 by decide,HiddenTile.advance,Ruler.origin,localRule,
    show j-1+1=j by omega,show j-1+2=j+1 by omega,
    put,if_neg (by omega),put,if_pos rfl,put,if_neg (by omega),e,l,Bool.or_false]

theorem Out.read (h : Out x j q b) :
    Read (frame x (wait b)) j (parity q) :=
  packet h.1.2 h.next

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge
