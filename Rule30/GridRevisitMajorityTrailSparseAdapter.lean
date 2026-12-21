import Rule30.GridRevisitMajorityTrailSparseWest
import Rule30.GridRevisitMajorityTrailSelect
import Rule30.GridRevisitVisitQuadPulseBeatWind

/-!
A reusable 138-cell receiver. Any one raw cell launches the complementary register regardless of its eastern neighbors. Every chosen finite continuation is present at the new register in the same orbit.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Sparse
open Ruler (frame)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows trit sample)
variable {x : Row} {s : Tape} {w t i : Nat}

def Armed (x : Row) (s : Tape) (w : Nat) :=
  ∀j<138+w,x (-1-↑j)=Raw.load s j

def virtual (x : Row) (s : Tape) :=
  Rec.concat (fun i=>x (200-↑i)) 201 (Raw.load s)

theorem Armed.matching (h : Armed x s w) (l : i≤338+w) (p : 2*t≤i) :
    frame x t (200-↑i)=steps (virtual x s) t i := by
  induction t generalizing i with
  | zero =>
    rw [Ruler.origin,steps,virtual,Rec.concat]
    split
    · rfl
    have r := h (i-201) (by omega)
    rwa [show 200-(↑i:Int)= -1-↑(i-201:Nat) by omega]
  | succ t ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm 2 i] at *
    rw [next,steps,push,show 200-(↑(i+2:Nat):Int)+1=200-↑(i+1:Nat) by omega,
      show 200-(↑(i+2:Nat):Int)+2=200-↑i by omega,
      ih (i:=i+2) (by omega) (by omega),ih (i:=i+1) (by omega) (by omega),
      ih (i:=i) (by omega) (by omega)]

structure Issued (x : Row) (s : Tape) (w : Nat) (b : Bool) : Prop where
  pulse : Shows x 139 (Field.register b)
  west : ∀j<w, x (-139-↑j)=s j

theorem Armed.deliver (h : Armed x s w) :
    Issued (frame x 85) s w (!x 0) := by
  have e : drop (virtual x s) 201=Raw.load s := Rec.tail _ _ _
  obtain ⟨m,f⟩:=Raw.run (by decide) e
  have a : virtual x s (201-1)=x 0 := by
    rw [virtual,Rec.concat,if_pos (by decide)]
    exact congrArg x (by decide)
  rw [a] at m
  constructor
  · intro t l
    have q := sample m.future l
    rw [←steps_add,show 201+138=337+2 from rfl,Growth.decode] at q
    have b : (Field.register (!x 0)).length≤12 := by cases x 0 <;> decide
    rw [Visit.Quad.Pulse.Beat.Toggle.trit,←Ruler.add,show 2-(↑(139:Nat):Int)=200-↑(337:Nat) by decide,
      show 1-(↑(139:Nat):Int)=200-↑(338:Nat) by decide,
      h.matching (i:=337) (by omega) (by omega),h.matching (i:=338) (by omega) (by omega)]
    exact q
  intro j l
  rw [show (-139:Int)-↑j=200-↑(339+j:Nat) by omega,
    h.matching (i:=339+j) (by omega) (by omega)]
  exact congrFun f j

def stock (s : Tape) (w : Nat) : Row := fun j=>
  if -↑(138+w:Nat)≤j then Raw.load s (-1-j).toNat else false

def receiver (w : Nat) (f : Data) (s : Tape) : Row := wire (clock (138+w)) f (stock s w)

theorem recurring (w : Nat) (f : Data) (s : Tape) (k : Nat) :
    Issued (frame (receiver w f s) (date (clock (138+w)) k+85)) s w (!parity f k) := by
  obtain ⟨m,v⟩ := gate (138+w) f (stock s w) k
  have a : Armed (frame (receiver w f s) (date (clock (138+w)) k)) s w := by
    intro j l
    rw [receiver,v _ (by omega) (by omega),stock,if_pos (by omega)]
    exact congrArg _ (by omega)
  rw [←m,Ruler.add]
  exact a.deliver

end Trail.Sparse

end Rule30.Grid.Revisit.Majority
