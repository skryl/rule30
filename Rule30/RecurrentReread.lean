import Rule30.RecurrentAppendContrast

/-!
Physical receivers for completed writes. All three layouts sample
at the same delay after a pair's low write. Flipping a receiver
output changes the complete packet at the next receiver.
-/
namespace Rule30.Recurrent.Reread
open Rule30.Packet Plan.Packed Routing Routing.Op Stride
open Append (Kind)

def number : Kind → Nat
  | .loaded => 0
  | .add false => 1
  | .add true => 2

def turns : Kind → Nat
  | .loaded => 113
  | .add false => 196
  | .add true => 133

def tick : Kind → Nat
  | .loaded => 1
  | .add false => 2
  | .add true => 9

def cell : Kind → Nat
  | .loaded => 71
  | .add false => 72
  | .add true => 61

def phase : Kind → Bool → Phase
  | .loaded, g => advance (Line.signal g) 17
  | .add false, g => Line.signal g
  | .add true, g => advance (Line.signal g) 1

def point (k : Kind) : Int := ↑(cell k)-19*(turns k:Int)

theorem bounds (k : Kind) : tick k ≤ 9 ∧ cell k ≤ 72 ∧
    -3700 ≤ point k ∧ point k ≤ -2000 ∧ 13*turns k-Append.time k + tick k = 1411 := by
  cases k with
  | loaded => decide
  | add b => cases b <;> decide

def Receiver (x : Row) (k : Kind) (g : Bool) :=
  ∃ y, Line.At x (Line.clock 32 y) (phase k g)

theorem receiver {x : Row} {k : Kind} {g : Bool} (h : Ready x (phase k g)) : Receiver x k g :=
  ⟨ground,h.base.trans (Line.fixed_clock _),h.data⟩

theorem probe {x : Row} {k : Kind} {g : Bool} (h : Has x 0 102 (word (phase k g))) :
    Ruler.frame x (tick k) (cell k) = g := by
  have := bounds k
  have a := h.after (m:=102-2*tick k) (tick k) (by omega)
  have z : (evolve (word (phase k g)) (tick k)).testBit (cell k) = g := by
    cases k with
    | loaded => cases g <;> decide +kernel
    | add b => cases b <;> cases g <;> decide +kernel
  rw [← z,a _ (by omega),Ruler.frame]
  congr 1
  omega

def hit (x : Row) (k : Kind) (e : Bool) :=
  Dual.mark (run x (tick k)) (↑(cell k)+↑(tick k)) e

def settled (x : Row) (k : Kind) (e : Bool) : Row :=
  fun i => run (hit x k e) (416-tick k) (i-192)

private def wordIn (k : Kind) (g e : Bool) :=
  Dual.flip (evolve (join 1 608 (prior 32) (word (phase k g))) (tick k)) (608+cell k) e

private def route (k : Kind) (g e : Bool) := parse
  ["333133133333333333331333333331313333333313333333333333333313333331333333333333333333333333333313333331333333333333333333333333333313333331333333313",
   "3333333333331313333333333333333333331133333333333333333333313333333333333333333333333333333333333331133333333333333333333333333313333333333331133",
   "333313333333333133333333133333333333331333333331313333333313333333333333333313333331333333333333333333333333333313333331333333333333333333333331133",
   "3333133333133333333333333333333333333333333333333313333131333333113333333331311333333333313313333333313333333313333333333333333333331333333331313333311",
   "13333333331333333333333313333333313133333333133333333333333333133333313333333333333333333333333333133333313333333333333333333333333333133333313333",
   "133333333331333333331333333333333333333331333333333333333333333133333333333333333333333333333333333333311333333333333333333333333333133333333331",
   "3313133333333313133331333333331333333333333313333333313133333333133333333333333333133333313333333333333333333333333333133333313333333333333333333331",
   "33131333333313333333331333333333333333333333333333333333333333333133333333133333333333333333333313333333313133333333133333333333333333133333313333",
   "33333333333333333333313333333313333333333333333333331333333331313333333313333333333333333313333331333333333333333333333333333313333331333333313",
   "33333333333333333333333331333333333333333333333333333333333333133333333331313333333313333333333333333333331333333331313333333313333333333331133",
   "3333333333311333333333333333313313333333313333333313333333333333333333331333333331313333333313333333333333333313333331333333333333333333333331133",
   "33313333333333333133333333333333133333333333333333333333333333333333133133333333333333311333333333333333333313333333333333333313333331333333313"][4*number k+2*g.toNat+e.toNat]!

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem verified (k : Kind) (g e : Bool) :
    elapsed (route k g e) = 416-tick k ∧
    checkSteps (word (phase k (g ^^ e))) 102 (710-2*tick k) (wordIn k g e)
       (route k g e) = true := by
  cases k with
  | loaded => cases g <;> cases e <;> constructor <;> rfl
  | add b => cases b <;> cases g <;> cases e <;> constructor <;> rfl

variable {x : Row} {k : Kind} {g : Bool}

theorem Receiver.probe (r : Receiver x k g) :
    Ruler.frame x (tick k) (cell k) = g := by
  obtain ⟨_,h⟩ := r
  exact Reread.probe h.data

theorem Receiver.packet (r : Receiver x k g) (e : Bool) :
    Has (settled x k e) 0 102 (word (phase k (g ^^ e))) := by
  obtain ⟨y,h⟩ := r
  have a := bounds k
  have prev : Has x (-608) 608 (prior 32) := by
    have f := before (x:=ground) (fun _ _ => rfl) 32 (by decide)
    intro i hi
    rw [h.base _ (by omega),Line.command_word 32 y _ (by omega) (by omega),f _ hi]
    rfl
  have b : Has (hit x k e) (-608+↑(tick k)) (710-2*tick k) (wordIn k g e) := by
    have q := Dual.mark_bit ((prev.append h.data).after (m:=710-2*tick k) (tick k)
      (by omega)) (608+cell k) e
    rw [show -608+↑(tick k)+↑(608+cell k) = ↑(cell k)+↑(tick k) by omega] at q
    exact q
  have d := sound b (verified k g e).2
  rw [(verified k g e).1] at d
  intro i hi
  rw [d i hi,settled]
  congr 1
  omega

end Rule30.Recurrent.Reread
