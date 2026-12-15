import Rule30.WatchHeadGaugeBits
import Rule30.Quad.GliderRewind

/-! At a prearranged zero-test boundary, a four-ray adapter turns the
first test into the control bit of an entirely new Boolean pulse. The
source above the adapter still owes all of its previous delay. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

structure Countdown (x : Row) (j : Int) (n : Nat) (q : Bool) : Prop where
  wait : Quiet x j 8 (15*n)
  arrives : unit q (frame x (15*n)) j

def Gate (x : Row) (j : Int) := Has x (j-4) 4 3

variable {x : Row} {j : Int} {n : Nat} {q : Bool}

theorem Countdown.zero (h : Countdown x j 0 q) : unit q x j := by
  simpa only [Nat.mul_zero,origin] using h.arrives

theorem Countdown.next (h : Countdown x j (n+1) q) :
    Countdown (frame x 15) j n q := by
  constructor
  · intro r l
    rw [←add]
    have w := h.wait (15+r) (by omega)
    simpa only [Rail,beat,drive,show (8+(15+r))%15=(8+r)%15 by omega] using w
  rw [←add,show 15+15*n=15*(n+1) by omega]
  exact h.arrives

theorem Countdown.upper (h : Countdown x j n q) :
    x j=false ∧ x (j+1)=decide (n=0) ∧ frame x 1 j=true := by
  cases n with
  | zero =>
    have a := h.zero 0 (by decide)
    have b := h.zero 1 (by decide)
    have c := Quad.Glider.after h.zero 1 (m:=1) (by decide) 0 (by decide)
    simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at a b c
    rw [←a,←b,←c]
    cases q <;> decide +kernel
  | succ n =>
    have a := h.wait 0 (by omega)
    have c := (h.wait 1 (by omega)).1
    rw [origin] at a
    have b : (x j || x (j+1))=false := a.2
    exact ⟨a.1,(Bool.or_eq_false_iff.mp b).2,c⟩

theorem Gate.bits (g : Gate x j) :
    x (j-4)=true ∧ x (j-3)=true ∧ x (j-2)=false ∧ x (j-1)=false := by
  have a := g 0 (by decide)
  have b := g 1 (by decide)
  have c := g 2 (by decide)
  have d := g 3 (by decide)
  rw [show j-4+↑(0:Nat)=j-4 by omega] at a
  rw [show j-4+↑(1:Nat)=j-3 by omega] at b
  rw [show j-4+↑(2:Nat)=j-2 by omega] at c
  rw [show j-4+↑(3:Nat)=j-1 by omega] at d
  exact ⟨a.symm,b.symm,c.symm,d.symm⟩

theorem Gate.switch (g : Gate x j) (h : Countdown x j n q) :
    unit (decide (n=0)) (frame x 1) (j-4) := by
  obtain ⟨a,b,c⟩ := h.upper
  obtain ⟨u,v,w,y⟩ := g.bits
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with e|e|e|e|e
  · rw [e,show j-4+↑(0:Nat)=j-4 by omega,HeadGauge.tick,
      show j-4+1=j-3 by omega,show j-4+2=j-2 by omega,u,v,w]
    cases decide (n=0) <;> rfl
  · rw [e,show j-4+↑(1:Nat)=j-3 by omega,HeadGauge.tick,
      show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,v,w,y]
    cases decide (n=0) <;> rfl
  · rw [e,show j-4+↑(2:Nat)=j-2 by omega,HeadGauge.tick,
      show j-2+1=j-1 by omega,show j-2+2=j by omega,w,y,a]
    cases decide (n=0) <;> rfl
  · rw [e,show j-4+↑(3:Nat)=j-1 by omega,HeadGauge.tick,
      show j-1+1=j by omega,show j-1+2=j+1 by omega,y,a,b]
    cases decide (n=0) <;> rfl
  rw [e,show j-4+↑(4:Nat)=j by omega,c]
  cases decide (n=0) <;> rfl

theorem Gate.write (g : Gate x j) (h : Countdown x j n q) :
    frame x 1 (j-1)=decide (n=0) := by
  rw [show j-1=j-4+3 by omega]
  exact (g.switch h).raw

end Rule30.HeadFork
