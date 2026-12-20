import Rule30.TrackSpoolSpindleWatchRingPeriod

/-!
Indefinitely many full two-bit updates, with the previous result as
the next operand. The first pair comes from the active Watch contact.
An arbitrary command stream is allowed. Eventual periodicity of the
stock is proved separately for eventually periodic commands.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open StripPlan (Part)
open StripPlan.Ring (parts)
set_option maxHeartbeats 6500000
set_option maxRecDepth 5800

def plates (w : Nat → Op) : Nat → Part
  | 0 => adapter
  | i+1 => chip (script (code (w (i/3))) (i%3))
def orbit (w : Nat → Op) (q : State) : Nat → State
  | 0 => q
  | i+1 => w i (orbit w q i)
def Active (x : Row) (j : Int) (w : Nat → Op) (n : Nat) (q : State) :=
  Port x j q ∧ StripPlan.Ring.Loaded x j (plates w) (3*n+1)
def Armed (x : Row) (j : Int) (w : Nat → Op) (a b : Bool) :=
  Pair x j a b ∧ StripPlan.Ring.Loaded x j (plates w) 0

variable {x : Row} {j : Int} {a b : Bool} {w : Nat → Op} {n : Nat} {q : State}

theorem positive (w : Nat → Op) : StripPlan.Ring.Positive (plates w) := by
  intro i
  cases i
  · exact (by decide : 0<18)
  exact (by decide : 0<23)

theorem triple (w : Nat → Op) (n k : Nat) :
    parts (plates w) (3*n+1) (3+k)=compile (w n)++parts (plates w) (3*(n+1)+1) k := by
  rw [show 3+k=k+1+1+1 by omega,parts,parts,parts,
    show 3*n+1+1+1+1=3*(n+1)+1 by omega]
  simp only [plates,show 3*n/3=n by omega,show 3*n%3=0 by omega,
    show (3*n+1)/3=n by omega,show (3*n+1)%3=1 by omega,
    show (3*n+1+1)/3=n by omega,show (3*n+1+1)%3=2 by omega]
  rfl

theorem Armed.boot (h : Armed x j w a b) :
    Active (frame x 12) (j-18) w 0 (state a b) := by
  have g := h.2.ready (positive w) 1
  rw [parts] at g
  refine ⟨(receive h.1 g).1,?_⟩
  apply h.2.next (positive w)
  intro i l
  change i+18<24 at l
  rw [h.1 i (by omega)]
  exact (by decide : ∀a b : Bool,∀i : Fin 6,(pair a b).testBit i.val=false) a b ⟨_,by omega⟩

theorem Active.next (h : Active x j w n q) :
    Active (frame x 42) (j-69) w (n+1) (w n q) := by
  have u (k : Nat) := h.2.ready (positive w) (3+k)
  have e (k : Nat) : Port (frame x 42) (j-69) (w n q) ∧
      StripPlan.Ready (frame x 42) (j-69) (parts (plates w) (3*(n+1)+1) k) := by
    have z := u k
    rw [triple] at z
    exact transform h.1 z
  refine ⟨(e 0).1,?_⟩
  intro i
  have l := StripPlan.Ring.room (positive w) (3*(n+1)+1) (i+1)
  rw [(e (i+1)).2 i l,StripPlan.Ring.stock (positive w) _ _ i l]

theorem Armed.run (h : Armed x j w a b) (n : Nat) :
    Active (frame x (12+42*n)) (j-18-↑(69*n:Nat)) w n (orbit w (state a b) n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Int.natCast_zero,Int.sub_zero,orbit]
    exact h.boot
  | succ n ih =>
    rw [show 12+42*(n+1)=12+42*n+42 by omega,Ruler.add,
      show j-18-↑(69*(n+1):Nat)=j-18-↑(69*n:Nat)-69 by omega,orbit]
    exact ih.next

end Rule30.TrackSpool.Spindle.Watch.Four
