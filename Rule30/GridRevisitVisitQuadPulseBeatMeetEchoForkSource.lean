import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkFront

/-!
Exact timing on the final port, including the lead-in pulses while the logical operation is still underway.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Twin.Stage
open Field.Pair.Trio
open Three (western)

variable {x s : Tape} {n i w : Nat} {b : Bool} {o : Op}

private theorem adapt (hn : 2≤n) (h : Running x n i b) (d : drop x n=Reset.setup s) :
    Future x (n+354) ((stack (20+i)).reverse++fence) := by
  have t : drop (steps x (12*i)) n=prefixTape Reset.route (fillTrace (stack i) (reserve 20 s)) := by
    rw [Repeat.before,show trace _ _ _=_ from h.pulses,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet (Reset.recode b) hn h.mark t
  have p : Distance x (n+Field.width Reset.route) (20+i) := by
    rw [Distance,Nat.add_comm 20 i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from g,Field.across h.pulses t,
      Nat.add_comm i 20,append_train]
  rw [show Field.width Reset.route=354 by rfl] at p y
  apply p.future.join
  rw [List.length_reverse,stack,train_size,Nat.mul_add,Nat.add_comm (12*20),steps_add]
  exact y.future

def Op.depth (o : Op) (i : Nat) := o.ticks/12+4*o.next i

theorem Op.encode
    (g : Running x (n+262) (14+(if fire o.u o.v then 0 else 4*i)) (!fire o.u o.v))
    (d : drop x n=o.slot stock) :
    Future x (n+o.rays) ((stack (o.depth i)).reverse++fence) := by
  have t : drop x (n+262)=reserve 14 (o.rewards stock) := by
    rw [Rec.split,d,slot,load,show 262=20+(14+Field.width tail) by rfl,
      Rec.split,Rec.tail,Rec.split,Rec.tail,more]
    funext j;exact Field.late _ _ _
  rw [rewards,Words.choose,Words.setup,Reset.setup,fixed stable,fixed (prepend _ stable),
    materialStable _ (prepend _ stable)] at t
  have z := Words.inside (by omega) (Words.connector.mpr g) t
  have q := (Words.panel _ 0).after t
  rw [Words.length,Nat.zero_add] at q
  rw [Words.length,(Words.computed _ _ _ _ _).1,(Words.computed _ _ _ _ _).2,
    Words.connector,Nat.zero_add] at z
  have back : drop x (n+262+Words.rays (o.write+o.add))=Reset.setup stock := by
    rw [Reset.setup,fixed stable]; exact q
  have r := adapt (by omega) z back
  rw [rays,←Nat.add_assoc,←Nat.add_assoc]
  have e : o.depth i=20+(14+(if fire o.u o.v then 0 else 4*i)+
      (Words.periods (o.write+o.add)+4*Words.select o.write o.add (!fire o.u o.v))) := by
    unfold depth ticks next test Words.select Words.duration
    cases fire o.u o.v <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] <;> omega
  rw [e]; exact r

theorem Op.source (hn : 2≤n) (h : Future x n ((stack (4*i)).reverse++fence))
    (d : drop x n=o.slot stock) :
    Future x (n+o.rays) ((stack (o.depth i)).reverse++fence) := by
  rw [slot] at d
  obtain ⟨g,_⟩ := normal hn h d
  exact encode g d

theorem source {y : Row} (e : 2≤w) (a : Reset.Stored y w (4*i))
    (d : drop (western y) w=o.slot stock) :
    2≤w+o.rays ∧ Reset.Stored y (w+o.rays) (o.depth i) ∧
    drop (western y) (w+o.rays)=stock := by
  let m := 100+96*(i+o.depth i)
  have v := view y m
  have h := (v.history e (u:=(stack (4*i)).reverse++fence)
    (by rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
        unfold m;omega)).mpr a
  have z := Op.source (by omega) h ((v.tail (w:=w) (by omega)).trans d)
  rw [Nat.add_assoc] at z
  refine ⟨by omega,(v.history (by omega) ?_).mp z,?_⟩
  · rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
    unfold m;omega
  rw [Rec.split,d,o.endStock]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
