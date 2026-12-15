import Rule30.TwoReachEastCounter

/-!
A physical control wire inside the east wake. Replacing site 509
by a supplied bit selectively clears the high bit of a two-bit
register. The low bit is preserved. A fresh ordinary four-phase
word is present after four cycles. This is a local two-bit gate,
with no assertion that the entire unbounded magnitude is rewritten.
-/
namespace Rule30.Two.Reach.East.Dial
open Recurrent (frame frame_add)
open Packet Plan.Packed Stride
open Routing.Op (LeftEq)

def write (x : Row) (c : Bool) : Row := fun i => if i=509 then c else x i
def update (q : Phase) (c : Bool) : Phase := if c && q==3 then 1 else q
def settle (x : Row) (c : Bool) := frame (write x c) 60

theorem single (x : Row) (i : Int) : write x false i≠write x true i ↔ i=509 := by
  by_cases g : i=509 <;> simp [write,g]

theorem specification (q : Phase) (c : Bool) :
    (update q c).val.testBit 0=q.val.testBit 0 ∧
    (update q c).val.testBit 1=(q.val.testBit 1 && !(c && q.val.testBit 0)) := by
  decide +revert +kernel

private def changed (q : Phase) (c : Bool) :=
  if (word q).testBit 509=c then word q else word q ^^^ 2^509

private def stock := 0x11252b39071c21def8feb547b5af4720bb0792ad48adeafd25ca275f661deadea4cd3dd55acaf7a4677f565f30e004cdbdd6f9762ff1d89d15487387a2ebb723f955fc20979f18b

private def plan (q : Phase) (c : Bool) := Stride.parse ([
  "1333333333333333333331333333333333333333133333333333133333333333333331333333333333333333333133113333333333333333133333333333333333333333",
  "33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331333333133113333133333333313333",
  "131333313333333333313313133333333313313333333333333333333333333333333133333333333333333313333333333313333333333333333133333333333333333333",
  "3333113333313333333333333313333333333333331133331333331331333333333333331331133333333333333331333133333333333333313333333333313333133133333333",
  "1333333333333333333333333133331333333333333333333333313333333333333333333333333333331333333133113333333333333333133333333333333333333333",
  "3333333333333333333333333333333333333333331333333333333333333133333333333133333333333333331333333333333333333333133113333133333333313333",
  "13133331333333333133333331333331331333333333333331331133333333333333331333133333333333333313333333333313333333333333333133333333333333333333",
  "333311333333331333333311333333333333333333333333333331333333333333333333333333333333333333333333333331133333313133333333333333333333313331"][4*c.toNat+q.val]!)

set_option maxHeartbeats 3000000 in
private theorem left_word : Has rotations.tape (-570) 570 stock := by
  have v : ∀ i : Fin 570, stock.testBit i.val=
      Feedback.Five.Dwell.profile (-570+i.val) := by decide +kernel
  exact fun i l => v ⟨i,l⟩

set_option maxHeartbeats 7000000 in
private theorem valid (q : Phase) (c : Bool) :
    elapsed (plan q c)=390 ∧
      checkSteps (word (update q c+2)) 537 1107
        (join 1 570 stock (changed q c)) (plan q c)=true := by
  decide +revert +kernel

variable {x : Row} {q : Phase}

set_option exponentiation.threshold 1024 in
private theorem written (h : Ready x q) (c : Bool) : Has (write x c) 0 537 (changed q c) := by
  intro i l
  by_cases e : i=509
  · subst i
    rw [write,if_pos (by decide),changed]
    split
    next g => exact g
    next g =>
      rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl,Bool.xor_true]
      exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ g
  rw [write,if_neg (by omega),changed]
  split
  · exact h.east i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
  exact h.east i l

/-- After 390 ticks, rejoin the standard dial two increments ahead. -/
theorem Ready.rejoin (h : Ready x q) (c : Bool) :
    Ready (frame (write x c) 30) (update q c+2) := by
  have west : LeftEq (write x c) rotations.tape := by
    intro i l
    rw [write,if_neg (by omega),h.west _ l]
  have a : Has (write x c) (-570) 570 stock :=
    fun i l => (left_word i l).trans (west _ (by omega)).symm
  have g := Stride.sound (a.append (written h c)) (valid q c).2
  rw [(valid q c).1] at g
  refine ⟨Stock.invariant west _,?_⟩
  intro i hi
  rw [g i hi,frame]
  congr 1
  omega

theorem Ready.settled (h : Ready x q) (c : Bool) : Ready (settle x c) (update q c) := by
  have g := (h.rejoin c).next.next
  have v : ∀ z : Phase, z+2+1+1=z := by decide +kernel
  rw [← frame_add,← frame_add,v] at g
  exact g

theorem Ready.raw (h : Ready x q) (c : Bool) (table : Fin 16) :
    run (write x c) 780 (↑(tap table)-360)=table.val.testBit (update q c).val :=
  (h.settled c).flag table

/-- The intervention changes a raw site four cells closer to the
moving core exactly on the joint-high input. -/
theorem Ready.inward (h : Ready x q) :
    run (write x false) 780 145≠run (write x true) 780 145 ↔ q=3 := by
  have eq (c : Bool) : run (write x c) 780 145=(9:Nat).testBit (update q c).val :=
    h.raw c 9
  rw [eq,eq]
  exact (show ∀ r : Phase, (9:Nat).testBit (update r false).val≠
      (9:Nat).testBit (update r true).val ↔ r=3 by decide +kernel) q

end Rule30.Two.Reach.East.Dial
