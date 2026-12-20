import Rule30.BobbinLogicTailBoundaryPulseNand

/-! A three-trit gate contact becomes an operand register on common
stock. The fourth and later trits are not supplied to the installer. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Meet
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Link

variable {x s : Tape} {n : Nat} {z : Bool}

def finish (z : Bool) := [Growth.triple true z, if z then cold else hot, if z then warm else cold]
def mark (z : Bool) := if z then digits "2212" else digits "22202"
def bridge := parse "0100"
def load (s : Tape) := Rec.concat (Nat.testBit 8) 4 (prefixTape bridge (reserve 3 s))

private theorem test (z : Bool) (r : Carry) (v : Trace) :
    examine 2 8 (r::v) (finish z) (mark z)=true := by
  have e : examine 2 8 [r] (finish z) (mark z)=true := by
    cases z <;> cases r <;> decide +kernel
  cases z <;> exact e

private theorem a1 : Works (digits "22202") (digits "20021220122121") [false] 0 := by
  apply Field.single; decide +kernel
private theorem a2 : Works (digits "20021220122121") (digits "202021") [true] 2 := by
  apply Field.single; decide +kernel
private theorem a3 : Works (digits "202021") (digits "1220") [false] 1 := by
  apply Field.single; decide +kernel
private theorem a4 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply Field.single; decide +kernel
private theorem b1 : Works (digits "2212") (digits "200212201222") [false] 0 := by
  apply Field.single; decide +kernel
private theorem b2 : Works (digits "200212201222") (digits "1222") [true] 2 := by
  apply Field.single; decide +kernel
private theorem b3 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply Field.single; decide +kernel
private theorem b4 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single; decide +kernel

theorem transfer (z : Bool) : Works (mark z) (register (!z)) bridge 3 := by
  intro x s n
  cases z
  · exact a1.follow (a2.follow (a3.follow a4))
  · exact b1.follow (b2.follow (b3.follow b4))

theorem run (hn : 2≤n) (h : Future x n (finish z)) (d : drop x n=load s) :
    Mark (steps x 36) (n+66) (register (!z)) ∧ drop (steps x 36) (n+66)=s := by
  obtain ⟨w,k⟩ := Stage.unpack d
  have e := examine_ok (l:=2) hn w (by rw [trace] :
    trace x n 4=state x n::trace (scan x) n 3) h (test z _ _)
  obtain ⟨u,v⟩ := packet (transfer z) (by omega) ⟨e⟩ k
  have f : drop x (n+66)=reserve 3 s := endStock k
  have g : trace (steps x 36) (n+66) 36=stack 3 := u
  exact ⟨v,by rw [Repeat.before,g,f,reserve,Repeat.packed]⟩

theorem extend (w s : Tape) (h : ∀i<66,w i=load s i) : ∃s',w=load s' := by
  refine ⟨fillTrace (stack 3) (drop w 66),?_⟩
  funext i
  by_cases l : i<66
  · rw [h i l]
    by_cases u : i<4
    · rw [load,load,Rec.concat,Rec.concat,if_pos u,if_pos u]
    rw [load,load,Rec.concat,Rec.concat,if_neg u,if_neg u]
    exact Field.early _ _ _ _ (by rw [show width bridge=62 by rfl];omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 66≤i by omega)
  rw [load,Rec.concat,if_neg (by omega : ¬66+i<4),reserve,Repeat.unpacked,
    show 66+i-4=width bridge+i by rw [show width bridge=62 by rfl];omega,late]
  rfl

end Field.Pair.BoundaryPulse.Meet

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
