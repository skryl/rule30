import Rule30.QueueDialPinRovePath

/-! The scan and both delayed tests lie on one pair of adjacent cells. Its right edge moves by exactly one on each tick, west until the turn then east. Consecutive segments meet at their shared endpoint. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def tip (t z i a : Nat) : Int := ↑(t+a:Nat)-1-2*↑(z+min a (i/2):Nat)

theorem speed (t z i a : Nat) :
    tip t z i (a+1)=if a<i/2 then tip t z i a-1 else tip t z i a+1 := by
  unfold tip
  split <;> omega

theorem connects (t z i d : Nat) (h : i/2≤d) :
    tip t z i d=tip (t+d) (z+i/2) 0 0 := by
  unfold tip;omega

theorem opening : tip 8 0 0 0=7 := by rfl

theorem scanned (x : Row) (t z i m : Nat) (g : m≤i) :
    look z (frame x t) m=run x (t+m/2) (tip t z i (m/2)-↑(m%2:Nat)) := by
  rw [world]
  congr 1;unfold tip;omega

theorem sampled (x : Row) (t z i a : Nat) (h : i/2≤a) :
    frame (frame x t) a (offset z i)=run x (t+a) (tip t z i a-↑(i%2:Nat)) := by
  rw [←Ruler.add,frame]
  congr 1;unfold tip offset;omega

theorem two (x : Row) (t z i h : Nat) (l : i<16*h) :
    answerAt h (offset z i) (frame x t)=
      if run x (t+h*8) (tip t z i (h*8)-↑(i%2:Nat)) then
        some (run x (t+h*12) (tip t z i (h*12)-↑(i%2:Nat)))
      else none := by
  rw [answerAt,sampled _ _ _ _ _ (by omega),sampled _ _ _ _ _ (by omega)]

theorem segment {p : CTS.Program} {x : Row} {k n t r z : Nat}
    (f : walk p x k (n+1) t r z) :
    ∃s q y i b,walk p x k n s q y ∧ caught y (frame x s) i ∧
      i/2<2^(3*n)*8 ∧ s+2^(3*n)*12<t ∧
      answerAt (2^(3*n)) (offset y i) (frame x s)=some b ∧
      tip s y i (t-s)=tip t z 0 0 := by
  obtain ⟨s,q,y,b,d,h,⟨i,g,l,e,rfl⟩,_,rfl⟩ := f
  have u := Nat.two_pow_pos (3*n)
  refine ⟨s,q,y,i,b,h,g,by omega,by omega,e.symm,?_⟩
  rw [connects _ _ _ _ (by omega),show s+(s+d+2^(3*n)*28-s)=s+d+2^(3*n)*28 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
