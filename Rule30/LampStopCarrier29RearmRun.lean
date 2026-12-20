import Rule30.LampStopCarrier29RearmLoad
import Rule30.LampStopCarrier29RearmZero
import Rule30.LampStopCarrier29RearmPositive

/-! A destructive zero test controlled by an unbounded physical delay. Both results are full new counts on the same carrier. -/
namespace Rule30.LampStop.Carrier29.Rearm
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def program (d : Bool) (s : Tape) :=
  prep (head d) (cut d) (before d) (prep (tail d) (rest d) (waiting d) s)

theorem first (d h : Bool) : ∃cs,
    Field.Pair.Prime.parts (incoming h) (before d++mid d h) cs (cut d) (head d)=true := by
  cases d <;> cases h
  · exact ⟨_,firstPositiveShort⟩
  · exact ⟨_,firstPositiveLong⟩
  · exact ⟨_,firstZeroShort⟩
  · exact ⟨_,firstZeroLong⟩

theorem form (d h : Bool) : waiting d++signal (value d h).toNat=final d h := by
  cases d <;> cases h <;> decide +kernel

theorem second (d h : Bool) : ∃cs,
    Field.Pair.Prime.parts (mid d h) (waiting d++signal (value d h).toNat) cs
      (rest d) (tail d)=true := by
  rw [form]
  cases d <;> cases h
  · exact ⟨_,secondPositiveShort⟩
  · exact ⟨_,secondPositiveLong⟩
  · exact ⟨_,secondZeroShort⟩
  · exact ⟨_,secondZeroLong⟩

theorem test {x : Row} {n k : Nat} {s : Tape} {d : Bool} (l : 2≤n)
    (a : Arrival x n 0 (29*k)) (g : West x n=program d s) :
    Arrival (frame x (cost d)) (n+width d) 0 (29*(value d (decide (0<k))).toNat) ∧
    West (frame x (cost d)) (n+width d)=s := by
  obtain ⟨b,u⟩ := section_run l (inspect a) g (first d _)
  obtain ⟨c,v⟩ := section_run (by omega) b u (second d _)
  have j := And.intro (finish c) v
  rw [←Ruler.add,Nat.add_assoc,show (before d).length=split d by simp [before,carrier],
      show (waiting d).length=delay d by simp [waiting,carrier]] at j
  exact j

end Rule30.LampStop.Carrier29.Rearm
