import Rule30.HiddenFollowUnaryOrbit

/-!
An unbounded input delay chooses a persistent bit at a fixed physical
site. All incoming pulses have the same phase and symbol. An extra
2482 ticks of delay gives two more unary instructions before the pulse
crosses that site. Exactly one of the two inverts the moving bit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay
open HiddenFollow.Phase
open Unary (Op Program Ahead Live eval skip certified)
open HiddenTile.Relay (put)
open Ruler (frame)

def loop : Program := fun n => if n%2=0 then .hold else .invert
def bit (k : Nat) := decide (k%2=0)
def time (k : Nat) := 9966*k+500
def In (x : Row) (j : Int) (k : Nat) :=
  Ahead x j 18 loop ∧ Bridge.Arrival x j 18 State.low (2482*k)

theorem cycle (k : Nat) : skip loop (2*k)=loop := by
  funext i
  rw [skip,loop,loop,show (2*k+i)%2=i%2 by omega]

theorem alternate (d : Bool) (k : Nat) : eval loop d (2*k)=(d ^^ !bit k) := by
  induction k with
  | zero => cases d <;> decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,eval,eval,ih,
      show loop (2*k)=.hold by rw [loop,if_pos (by omega)],
      show loop (2*k+1)=.invert by rw [loop,if_neg (by omega)],
      show bit (k+1)=(!bit k) by unfold bit;apply Bool.eq_iff_iff.mpr;simp;omega]
    cases d <;> cases bit k <;> decide

variable {x : Row} {j : Int} {k : Nat}

theorem In.enter (h : In x j k) :
    Live (run x (time k)) (j-694) (bit k) loop := by
  have a := ((h.1.wait h.2.1).rephase h.2.2.2).sample h.2.2.1
  have g := a.travel certified (2*k)
  rw [←Ruler.add,←Ruler.add,cycle,alternate,show Tap.value State.low=true by decide,
    show (true ^^ !bit k)=bit k by cases bit k <;> decide,
    show 2482*k+(Tap.start State.low+1+3742*(2*k))=time k by
      rw [show Tap.start State.low=499 by rfl];unfold time;omega] at g
  have w := g.physical
  rw [show j-1194-4983*↑(2*k:Nat)+↑(time k)=j-694 by unfold time;omega] at w
  exact w

theorem In.raw (h : In x j k) : run x (time k) (j-175)=bit k := by
  have a := h.enter.1.raw
  rwa [show j-694+519=j-175 by omega] at a

theorem In.later (h : In x j k) (n : Nat) :
    run x (time k+7484*n) (j-175-2482*↑n)=(bit k ^^ !bit n) := by
  have a := (h.enter.travel certified (2*n)).1.raw
  rwa [frame,←run_add,alternate,show 3742*(2*n)=7484*n by omega,
    show j-694-4983*↑(2*n:Nat)+519+↑(7484*n:Nat)=j-175-2482*↑n by omega] at a

theorem In.causal (h : In x j k) (d : Bool) (n : Nat) :
    run (put (run x (time k)) (j-175) d) (7484*n) (j-175-2482*↑n)=(d ^^ !bit n) := by
  have a := ((h.enter.write d).travel certified (2*n)).1.raw
  rwa [frame,alternate,show 3742*(2*n)=7484*n by omega,
    show j-694-4983*↑(2*n:Nat)+519+↑(7484*n:Nat)=j-175-2482*↑n by omega,
    show j-694+519=j-175 by omega] at a

end Rule30.Grid.Revisit.PhaseCounter.Delay
