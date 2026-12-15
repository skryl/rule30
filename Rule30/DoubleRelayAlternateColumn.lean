import Rule30.DoubleTapePentFiveRun
import Rule30.DoubleRelayAlternateSimulation

/-! On the alternating program, a single vertical column supplies the
actual source head on every turn and the empty alarm. The same rule
covers changing a regenerated selector or suppressing a final write. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open FiveRead (complete)
def time (n : Nat) := 6566*n+6069
def detector (q : State) (a : Nat → Row) (t : Nat) := complete q (FiveRead.read a) t
def letter (c : Bool) (a : Nat → Row) (t : Nat) :=
  ∃ q,q≠0 ∧ symbol q=c ∧ detector q a t

theorem events (d : Data) (g : Good d) (b : Bool) (q : State) (t : Nat) :
    detector q (run (input d b)) t ↔ ∃ n,t=time n ∧ result d b n=q :=
  (FiveRead.track (track d g b)).view.events _ _

theorem quiet (d : Data) (g : Good d) (b : Bool) (t : Nat) :
    ¬detector 0 (run (input d b)) t := by
  rw [events d g]
  exact fun ⟨n,_,e⟩ => (alive d b n).1 e

theorem heads (d : Data) (g : Good d) (b c : Bool) (t : Nat) :
    letter c (run (input d b)) t ↔ ∃ n,t=time n ∧ (queue d b n).head?=some c := by
  constructor
  · rintro ⟨q,_,v,e⟩
    obtain ⟨n,r,rfl⟩ := (events _ g _ _ _).mp e
    exact ⟨n,r,by rw [(alive _ _ _).2,v]⟩
  rintro ⟨n,r,h⟩
  rw [(alive _ _ _).2] at h
  exact ⟨_,(alive _ _ _).1,Option.some.inj h,(events _ g _ _ _).mpr ⟨n,r,rfl⟩⟩

theorem fifo (d : Data) (g : Good d) (b : Bool) (k j : Nat)
    (u : j<(block d (swap b k)).length) :
    letter (block d (swap b k))[j] (run (input d b)) (time (k*turns d+(j+2))) :=
  (heads d g _ _ _).mpr ⟨_,rfl,payload _ _ _ _ u⟩

theorem selection (d : Data) (g : Good d) (b : Bool) (k : Nat) (q : State) (t : Nat) :
    detector q (edited d b k) t ↔
      (∃ n<k*turns d,t=time n ∧ result d b n=q) ∨
      ∃ n,t=time (k*turns d+n) ∧ result d (!(swap b k)) n=q :=
  FiveRead.afterEdit (track d g b) (replacement d g b k) _ _

theorem quietEdit (d : Data) (g : Good d) (b : Bool) (k t : Nat) :
    ¬detector 0 (edited d b k) t := by
  rw [selection d g]
  rintro (⟨n,_,_,v⟩|⟨n,_,v⟩) <;> exact (alive _ _ _).1 v

theorem exhaust (d : Data) (g : Good d) (b : Bool) (k : Nat) (l : swap b k=true) (t : Nat) :
    detector 0 (cut d b k) t ↔ ∃ n,t=time ((k+1)*turns d+n) := by
  change complete 0 (FiveRead.read (splice (input d b) (writeTime (boundary d k)))) t ↔ _
  rw [FiveRead.afterEdit (track d g b) (stopped d g b k l)]
  have h : (k+1)*turns d=boundary d k+1 := by rw [Nat.succ_mul];unfold boundary turns;omega
  rw [h]
  constructor
  · rintro (⟨n,_,_,v⟩|⟨n,e,v⟩)
    · exact absurd v (alive _ _ _).1
    cases n with
    | zero => exact absurd v (by decide)
    | succ n => exact ⟨n,by rw [show boundary d k+1+n=boundary d k+(n+1) by omega];exact e⟩
  rintro ⟨n,e⟩
  exact .inr ⟨n+1,by rw [show boundary d k+(n+1)=boundary d k+1+n by omega];exact e,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate.Column
