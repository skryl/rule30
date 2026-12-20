import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomPeriod

/-! Realization of the infinite streams by adjacent pairs of ordinary cells. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 5400
set_option maxHeartbeats 2400000

def Sends (x : Row) (t : Nat) (j : Int) (p : Stream) :=
  ∀i,port x (t+i) j=p i

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {l : List Op}

theorem wire (g : ∀i,i≤0 → ray x t i=tape p i) (u k : Nat) :
    port x (t+u) (-(2*(k:Int)))=lower k p u := by
  induction u generalizing k with
  | zero =>
    rw [Nat.add_zero,port,g _ (by omega),g _ (by omega),tape,tape]
    rw [show (-(-(2*(k:Int))-1)).toNat/2=k by omega,
      show (-(-(2*(k:Int))-1)).toNat%2=1 by omega,
      show (-(-(2*(k:Int)))).toNat/2=k by omega,
      show (-(-(2*(k:Int)))).toNat%2=0 by omega]
    rfl
  | succ u ih =>
    have a := portStep x (t+u) (-(2*↑(k+1:Nat)))
    rw [show -(2*(↑(k+1:Nat):Int))+2= -(2*(k:Int)) by omega,ih,ih] at a
    exact a.trans (valve _ _)

theorem realize (g : ∀i,i≤0 → ray x t i=tape p i) : Sends x t 0 p :=
  fun i=>wire g i 0

theorem Sends.move (g : Sends x t j (D p)) (d : port x t (j+2)=p 0) :
    Sends x t (j+2) p := by
  intro i
  induction i with
  | zero => exact d
  | succ i ih =>
    rw [←Nat.add_assoc,portStep,ih,g]
    exact valve _ _

theorem Sends.tail {q : Op} (g : Sends x t j (cat (q::l) p)) : Sends x (t+1) j (cat l p) := by
  intro i
  rw [show t+1+i=t+(i+1) by omega,g,cat]

theorem Sends.take (g : Sends x t j (cat l p)) :
    Feed x t j l ∧ Sends x (t+l.length) j p := by
  induction l generalizing t with
  | nil => exact ⟨trivial,g⟩
  | cons q l ih =>
    obtain ⟨a,d⟩ := ih g.tail
    rw [List.length_cons,show t+(l.length+1)=t+1+l.length by omega,Feed]
    exact ⟨⟨g 0,a⟩,d⟩

theorem Sends.across {a : Instruction} (g : Sends x t j (emit a p)) (d : read4 x t j=acc false) :
    Sends x t (j+4) (rails a p) := by
  have e : port x t (j+2)=D (rails a p) 0 := by
    have r : port x t (j+2)=zero := by
      rw [port,show j+2-1=j+1 by omega]
      exact Prod.ext (congrArg (fun z:Bits=>z.1) d) (congrArg (fun z:Bits=>z.2.1) d)
    rw [r,rails]
    cases polarity a.data a.invert <;> rfl
  have a1 : port x t (j+2+2)=rails a p 0 := by
    rw [show j+2+2=j+4 by omega,nextPair,d,rails]
    cases polarity a.data a.invert <;> rfl
  have w : Sends x t j (D (D (rails a p))) := g
  rw [show j+4=j+2+2 by omega]
  exact (w.move e).move a1

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
