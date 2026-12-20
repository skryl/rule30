import Rule30.BobbinLogicTailBoundaryPulseMeet

/-! Convert one bare cell into a field register. There is no hypothesis
on the other cells behind that bit or on the future trace. The loaded
side starts immediately after the bit and is common to both values. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Raw
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {n : Nat} {z : Bool}

def word : Nat := 0x36
def mark (z : Bool) := if z then digits "21222" else digits "21221"
def bridge := parse "11010000"
def load (s : Tape) :=
  Rec.concat word.testBit 8 (Repeat.unscan [cold] (prefixTape bridge (reserve 7 s)))

private theorem test (q a b c : Carry) (v : Trace) :
    examine 6 word (a::b::c::v) [q] (cold::mark q.bit)=true := by
  have e : examine 6 word [a,b,c] [q] (cold::mark q.bit)=true := by
    cases q <;> cases a <;> cases b <;> cases c <;> decide +kernel
  cases q <;> exact e

theorem classify (hn : 2≤n) (d : drop x n=load s) :
    Mark (steps x 1) (n+8) (mark (x (n-1))) ∧
    drop (steps x 1) (n+8)=prefixTape bridge (reserve 7 s) := by
  obtain ⟨w,r⟩ := Stage.unpack d
  let q := state (push x) n
  have h : Future x n [q] := future_cons.mpr ⟨rfl,rfl⟩
  have e : examine 6 word (trace x n 4) [q] (cold::mark q.bit)=true := by
    rw [trace,trace,trace]
    exact test _ _ _ _ _
  obtain ⟨a,b⟩ := future_cons.mp (examine_ok (l:=6) hn w rfl h e)
  have t : q.bit=x (n-1) := by
    have z := congrFun (RingScan.recover x) (n-1)
    change (state (push x) (n-1+1)).bit=x (n-1) at z
    rw [show n-1+1=n by omega] at z
    exact z
  rw [t] at b
  have v : trace (steps x 1) (n+8) 1=[cold] := by
    rw [trace]
    exact congrArg (fun y => [y]) a
  exact ⟨⟨b⟩,by rw [Repeat.before,v,r,Repeat.packed]⟩


private theorem edge0 : Works (digits "21221") (digits "200202020") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge1 : Works (digits "200202020") (digits "2002020002") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge2 : Works (digits "2002020002") (digits "20212122") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge3 : Works (digits "20212122") (digits "2002122121") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge4 : Works (digits "2002122121") (digits "20020200") [false] 1 := by
  apply Field.single; decide +kernel

private theorem edge5 : Works (digits "21222") (digits "200121") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge6 : Works (digits "200121") (digits "20021221") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge7 : Works (digits "20021221") (digits "20020") [false] 1 := by
  apply Field.single; decide +kernel

theorem receive (z : Bool) : Works (mark z) (register (!z)) bridge 7 := by
  intro x s n
  cases z
  · exact edge0.follow (edge1.follow (edge2.follow
    (edge3.follow (edge4.follow (Link.e10.follow
    (Link.e35.follow Link.e2))))))
  · exact edge5.follow (edge6.follow (edge7.follow
    (Link.e46.follow (Link.e10.follow (Link.e35.follow
    (Link.e2.follow Link.e26))))))

theorem run (hn : 2≤n) (d : drop x n=load s) :
    Mark (steps x 85) (n+138) (register (!x (n-1))) ∧ drop (steps x 85) (n+138)=s := by
  obtain ⟨y,p⟩ := classify hn d
  obtain ⟨u,v⟩ := packet (receive (x (n-1))) (by omega) y p
  have f : drop (steps x 1) (n+138)=reserve 7 s := endStock p
  have g : trace (steps (steps x 1) 84) (n+138) 84=stack 7 := u
  rw [show 85=1+84 from rfl,steps_add]
  exact ⟨v,by rw [Repeat.before,g,f,reserve,Repeat.packed]⟩

end Field.Pair.BoundaryPulse.Raw

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
