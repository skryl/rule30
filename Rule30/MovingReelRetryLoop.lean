import Rule30.MovingReelRetryLamp

/-! One western program is repeated forever. It has no initial
mask, phase switch, or preassigned number of losses. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan
open ForwardLoom.Braid (view view_run)
open Routing.Op (LeftEq Pins)

def pile : Nat → Row
  | 0 => fun _ => false
  | n+1 => unit (pile n)

def feeder : Row := fun i => pile ((-i).toNat+1) i

theorem pile.stable (m n : Nat) : Pins (pile m) (min m n) (pile n) := by
  induction m generalizing n with
  | zero => intro i l u;omega
  | succ m ih =>
    cases n with
    | zero => intro i l u;omega
    | succ n =>
      rw [pile,pile]
      intro i l u
      exact unit.same (ih n) i (by unfold speed;omega) u

theorem feeder.load : LeftEq feeder (unit feeder) := by
  intro i l
  have z : Pins (pile (-i).toNat) (-i).toNat feeder := by
    intro j u v
    exact pile.stable _ ((-j).toNat+1) j (by omega) v
  rw [feeder,pile]
  exact unit.same z i (by omega) l

def phase (i : Retry) : Nat → Retry
  | 0 => i
  | k+1 => (phase i k).next

def Sender (x : Row) (i : Retry) := Dispatch (view x 8) feeder i
def Receiving (x : Row) (i : Retry) := LeftEq x feeder ∧ i.readout.placed x
def Operating (x : Row) (t : Nat) (i : Retry) := Receiving (run x t) i

variable {x : Row} {i : Retry} {t : Nat}

theorem Sender.sent (h : Sender x i) : Arrival (Twin.after x 13 2) feeder i := by
  have a := Dispatch.sent h
  rw [show view x 8=Twin.after x 0 8 by rfl,Twin.combine] at a
  exact a

theorem Sender.consume (h : Sender x i) : Receiving (run x 17) i := by
  have a := h.sent.taken
  rw [Twin.combine,show Twin.after x (13+4) (2+ -2)=run x 17 by
    funext j;rw [Twin.after,view,show (2:Int)+ -2+j=j by omega]] at a
  exact a

theorem Receiving.trip (g : Receiving x i) : Trip x feeder i :=
  ⟨g.1.trans feeder.load,g.2⟩

theorem Sender.again (h : Sender x i) : Sender (run x speed) i.next := by
  have u := h.consume.trip.remade
  rw [Twin.after,←run_add] at u
  exact u

theorem Sender.each (h : Sender x i) (k : Nat) : Sender (run x (speed*k)) (phase i k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,phase];exact ih.again

theorem Operating.each (h : Operating x t i) (k : Nat) :
    Receiving (run x (t+speed*k)) (phase i k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,run_add,phase]
    exact ih.trip.returns

theorem phase.quiet (k : Nat) : phase .quiet k=.quiet := by
  induction k with
  | zero => rfl
  | succ k ih => rw [phase,ih];rfl

theorem phase.initial (v : Bool) (k : Nat) :
    phase (Retry.initial v) k=if v then .quiet else if k%2=0 then .busy else .ready := by
  cases v with
  | true => exact phase.quiet k
  | false =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [phase,ih]
      by_cases q : k%2=0
      · simp [q,show (k+1)%2=1 by omega,Retry.next]
      simp [q,show (k+1)%2=0 by omega,Retry.next]

end Retry
end Rule30.MovingReel
