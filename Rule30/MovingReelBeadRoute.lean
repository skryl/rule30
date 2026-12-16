import Rule30.MovingReelBead

/-!
After a positive left pass and a final right pass, the only
disputed residue is 3 versus 4. On a 3 the final five digits
vanish with no net phase change. On a 4 all residual left depths
give permanent survival.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (digits tree lift escaped decode drop Open allowed large survives)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select (spin)

def endDigit (b : Bool) : Digit := if b then 4 else 3
def residue (i : Nat) (b : Bool) :=
  State.mk 0 (digits (tree i)++[3,3,3,3,endDigit b])

/-- Before this source step, the write phase is two. -/
theorem emit (b : Bool) : put 2 (datum b)=[endDigit b] := by cases b <;> rfl

theorem finalPass (i : Nat) (b : Bool) : turn (current i 0 b)=residue i b := by
  change send 0 (digits (lift (tree i))++part 0 b)=_
  have e : send 0 (part 0 b)=⟨0,[3,3,3,3,endDigit b]⟩ := by cases b <;> rfl
  rw [send.append,(decode _).1,e]
  rfl

theorem discharged (i : Nat) : turn (residue (i+1) false)=Peel.alone i := by
  change send 0 (digits (lift (tree i))++[3,3,3,3,3])=_
  rw [send.append,(decode _).1,show send 0 [3,3,3,3,3]=⟨0,[]⟩ from rfl]
  simp [pre,Peel.alone]

theorem ending (i : Nat) : turns (residue i false) (i+1)=⟨4,[]⟩ := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [turns,Nat.add_comm i 1,turns.add, Nat.add_comm 1 i]
    change turn (turns (turn (residue (i+1) false)) i)=_
    rw [discharged,show turns (Peel.alone i) i=Peel.alone 0 by
      simpa only [Nat.zero_add] using Peel.peelAlone 0 i]
    rfl

theorem never (xs : Tape) (a : Open xs) : ¬drains ⟨4,xs⟩ :=
  fun ⟨k,h⟩=>survives _ a k h

theorem divertedOpen (j : Nat) (b : Bool) : Open (diverted j b) := by
  refine ⟨by simp [diverted],?_⟩
  intro r h
  have e (w : List Bool) (l : r∈escaped w) : r≠3 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp l
    cases v <;> decide
  rcases List.mem_append.mp h with g|g
  · exact e _ g
  rcases List.mem_cons.mp g with rfl|g
  · cases b <;> decide
  exact e _ g

theorem passedOver (j : Nat) (b : Bool) : ¬drains (sectionAt 0 (j+1) b) := by
  rw [Depth.drop _ 1]
  change ¬drains (send 0 (digits (tree 0)++part (j+1) b))
  rw [send.append,show send 0 (digits (tree 0))=⟨4,[]⟩ from rfl,high]
  exact never _ (divertedOpen _ _)

theorem steady (n : Nat) :
    turns ⟨0,[0,0,0,0]⟩ n=⟨0,[0,0,0,0]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turns,ih];rfl

theorem tie (b : Bool) : ¬drains (sectionAt 0 0 b) := by
  cases b with
  | false =>
    rw [Depth.drop _ 1]
    exact never [2,2,2,2,2] (by unfold Open;decide)
  | true =>
    rw [Depth.drop _ 2,show turns (sectionAt 0 0 true) 2=⟨0,[0,0,0,0]⟩ from rfl]
    rintro ⟨k,h⟩
    rw [steady] at h
    contradiction

theorem firstLoss (i : Nat) :
    turn (residue (i+1) true)=⟨4,digits (tree i)++[1,2]⟩ := by
  change send 0 (digits (lift (tree i))++[3,3,3,3,4])=_
  rw [send.append,(decode _).1]
  rfl

theorem lossTwo (i : Nat) :
    turns (residue (i+2) true) 2=⟨4,escaped (tree i)++[1,0]⟩ := by
  rw [turns,turns,turns,firstLoss]
  change send 4 (digits (lift (tree i))++[1,2])=_
  rw [send.append,(decode _).2]
  rfl

theorem blocked (i : Nat) : ¬drains (residue i true) := by
  match i with
  | 0 =>
    rw [Depth.drop _ 3]
    exact never [4] (by unfold Open;decide)
  | 1 =>
    rw [Depth.drop _ 4]
    exact never [4,1] (by unfold Open;decide)
  | k+2 =>
    rw [Depth.drop _ 2,lossTwo]
    apply never
    refine ⟨by simp,?_⟩
    intro r h
    rcases List.mem_append.mp h with g|g
    · exact (allowed _ (large k)).2 r g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl <;> decide

theorem terminal (i : Nat) (b : Bool) : drains (current i 0 b) ↔ b=false := by
  rw [Depth.drop _ 1,show turns (current i 0 b) 1=residue i b from finalPass _ _]
  cases b with
  | false => exact iff_of_true ⟨i+1,by rw [ending]⟩ rfl
  | true => exact iff_of_false (blocked i) (by decide)

end Rule30.MovingReel.Bead
