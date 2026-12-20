import Rule30.BobbinLogicTailBoundaryPulsePostLive

/-! One cell of a passive field can start the clock failure. With the
zero bit the field is an ordinary passive word. With the one bit exactly
the same incoming pulse train creates a register after four pulses.
The remaining western payload is common, including its far exterior. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Pin
variable {x s : Tape} {n j k : Nat} {b : Bool}

def head (b : Bool) := 0xf8ba8f8ba8f8a3e28f8ba8+b.toNat
def gate (b : Bool) (s : Tape) := Rec.concat (head b).testBit 88 s
def pass := parse "10011"

theorem one (b : Bool) (s : Tape) (i : Nat) :
    gate b s i=if i=0 then b else gate false s i := by
  have q : ∀b : Bool,∀i : Fin 88,(head b).testBit i.val=
      if i.val=0 then b else (head false).testBit i.val := by decide +kernel
  by_cases e : i<88
  · rw [gate,gate,Rec.concat,Rec.concat,if_pos e,if_pos e]
    exact q b ⟨i,e⟩
  rw [gate,gate,Rec.concat,Rec.concat,if_neg e,if_neg e,if_neg (by omega)]

theorem clear (s : Tape) : gate false s=prefixTape pass s := by
  have f : ∀i : Fin 88,(head false).testBit i.val=prefixTape pass empty i.val :=
    by decide +kernel
  funext i
  by_cases e : i<88
  · rw [gate,Rec.concat,if_pos e,Field.early pass s empty _ e]
    exact f ⟨i,e⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 88≤i)
  rw [gate,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  exact (Field.late pass s i).symm

theorem pulse (hn : 2≤n) (q : Distance x n 5) (d : drop x n=gate true s) :
    Running x (n+88) 4 true ∧ drop x (n+88)=s := by
  obtain ⟨w,v⟩ := Stage.unpack d
  have check : examine 86 (head true) [] (stack 5).reverse
      ((stack 4).reverse++Field.register true)=true := by decide +kernel
  rw [past_irrelevant (by decide : 4≤(stack 5).reverse.length) _ _ _ (trace x n 4)] at check
  have g := examine_ok (l:=86) hn w rfl q.future check
  obtain ⟨a,c⟩ := Live.split g
  rw [stack,train_size] at c
  rw [Fifteen.At,stack,train_size] at a
  exact ⟨⟨a,⟨c⟩⟩,v⟩

theorem contact (hn : 2≤n) (p : List Bool) (q : Distance x n (5+j))
    (d : drop x n=prefixTape p (gate true s)) :
    Running x (n+Field.width p+88) 4 true ∧ drop x (n+Field.width p+88)=s := by
  have y : drop (steps x (12*5)) n=prefixTape p (fillTrace (stack 5) (gate true s)) := by
    rw [Repeat.before,show trace _ _ _=_ from q.split.1,d]
    exact shiftStock _ _ _
  have f : Distance x (n+Field.width p) 5 := Field.across q.split.1 y
  exact pulse (by omega) f (endStock d)

theorem charge (hn : 2≤n) (q : Running x n 4 true)
    (d : drop x n=Charge.gains k (prefixTape Reset.route s)) :
    Future x (n+152*k+354) ((stack (4+8*k+20)).reverse++fence) ∧
    drop x (n+152*k+354)=s := by
  obtain ⟨a,u⟩ := Charge.fuel hn q d
  rw [show 8+(!true).toNat=8 by rfl] at a
  have f : Distance x (n+152*k) (4+8*k) := a.pulses
  have y : drop (steps x (12*(4+8*k))) (n+152*k)=
      prefixTape Reset.route (fillTrace (stack (4+8*k)) s) := by
    rw [Repeat.before,show trace _ _ _=_ from f,u]
    exact shiftStock _ _ _
  obtain ⟨g,z⟩ := packet (Reset.recode true) (by omega) a.mark y
  have e : Distance x (n+152*k+Field.width Reset.route) (4+8*k+20) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*(4+8*k)),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,Field.across f y,Nat.add_comm (4+8*k) 20]
    simp only [append_train]
  refine ⟨e.future.join ?_,endStock u⟩
  rw [List.length_reverse,stack,train_size,Nat.mul_add,steps_add]
  exact z.future

end Pin
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
