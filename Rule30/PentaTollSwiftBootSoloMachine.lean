import Rule30.PentaTollSwiftBootSoloTwinFIFO
import Rule30.PentaTollEyeCounter

/-! Exact source states at complete generations of the two growing
queues. These are two specific loops with unbounded counters. The
queue equations are physical hypotheses on the original orbit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

namespace Grow

theorem source (m n : Nat) :
    iterateSource (Two.CM.next Eye.growing) (Eye.stage m) (3*n)=Eye.stage (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Two.Quotient.compose,ih]
    rfl

theorem Ordered.counter {x : Row} {m n : Nat} (h : Live x) (v : Ordered x m n)
    (k : Nat) (l : k≤n) :
    let s := iterateSource (Two.CM.next Eye.growing) (Eye.stage m) (3*k)
    s.pc=0 ∧ s.y=0 ∧ pending x (word m) (cut m k)=word s.x := by
  dsimp only
  rw [source]
  exact ⟨rfl,rfl,v.snapshot h k l⟩

end Grow

namespace Twin

def program : Two.CM.Table := [.incX,.incX,.incX,.incY,.incY,.decX 0]
def stage (a b : Nat) : Two.CM.State := ⟨0,a,b⟩

theorem six (a b : Nat) :
    iterateSource (Two.CM.next program) (stage a b) 6=stage (a+2) (b+2) := by
  rfl

theorem source (a b k : Nat) :
    iterateSource (Two.CM.next program) (stage a b) (6*k)=stage (a+2*k) (b+2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Two.Quotient.compose,ih,six,show 2*(k+1)=2*k+2 by omega,
      Nat.add_assoc,Nat.add_assoc]

theorem Ordered.counters {x : Row} {a b n : Nat} (h : Live x) (v : Ordered x a b n)
    (k : Nat) (l : k≤n) :
    let s := iterateSource (Two.CM.next program) (stage a b) (6*k)
    s.pc=0 ∧ segment (seen x) 0 (date a b k)++pair s.x s.y=pair a b++sent x (date a b k) := by
  dsimp only
  rw [source]
  exact ⟨rfl,v.balance h l⟩

end Twin
end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
