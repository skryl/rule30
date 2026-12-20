import Rule30.GridRevisitVisitQuadPulseSwitch

/-!
An explicit periodic exterior for all countdown lengths and data. The eastern half-line is blank. The far west is one fixed 152-site word, with common absolute phase whenever the input lengths are chosen in a progression of step 19.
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

namespace Quad.Pulse.Switch
open Power (epoch)

def machine (i : Nat) (b c h : Bool) := Power.load i (board b c Wake.stock) h
def limit (i : Nat) := Power.start i+(192+152*(144+epoch i))
def material := Wake.stream 8

theorem marker (i : Nat) (b c h : Bool) (j : Nat) :
    machine i b c h j=if j=9 then h else machine i b c false j :=
  Power.pin i (board b c Wake.stock) h j

theorem gainTail (b c : Bool) :
    drop (board b c Wake.stock) (192+152*144)=Wake.stock := by
  have t : drop (reserve 4 Wake.stock) (152*48)=Wake.stock := by
    have f := Wake.restore (x:=Wake.stock) (n:=0) (by rw [Hidden.zero]) (stack 4)
      (by rw [Field.stack,Field.train_size])
    rw [Field.stack,Field.train_size,Nat.zero_add] at f
    exact f
  have q : drop (prefixTape finish (reserve 4 Wake.stock)) (76+152*48)=Wake.stock := by
    rw [Rec.split]
    have e : drop (prefixTape finish (reserve 4 Wake.stock)) 76=reserve 4 Wake.stock :=
      Field.endStock (x:=prefixTape finish (reserve 4 Wake.stock)) (n:=0) (w:=finish)
        (by rw [Hidden.zero])
    rw [e,t]
  have g := Wake.clear (k:=0) q prior
  have u := Wake.clear g pilot
  rw [board,show 192+152*144=116+(76+152*48+152*prior.length+152*pilot.length) from rfl,
    Rec.split,Rec.tail,rest,inlet,u]
  have w : Wake.stream (0+prior.length+pilot.length)=Wake.stock := by
    have y := Wake.restore (x:=Wake.stock) (n:=0) (by rw [Hidden.zero])
      (pilot++prior) (by decide)
    have z := Wake.clear (x:=Wake.stock) (n:=0) (k:=0) (by rw [Hidden.zero];rfl) (pilot++prior)
    exact z.symm.trans y
  exact w

theorem phase (u v : Nat) (e : u%12=v%12) : Wake.stream u=Wake.stream v := by
  have a (w : List Bool) : Wake.field u w empty=Wake.field v w empty := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [Wake.field,Wake.field,ih]
      simp only [Wake.value,Wake.small,TwentyThree.ArrayBit.Parallel.Ripple.wheel,e]
  funext j
  rw [Wake.stream,Wake.stream,a]

theorem exterior (i : Nat) (b c h : Bool) :
    drop (machine i b c h) (limit i)=material := by
  have e := Wake.clear (k:=0) (gainTail b c) (sequence (Power.length i))
  have z : (sequence (Power.length i)).length=epoch i := by
    rw [sequence,List.length_append,Field.stack,Field.train_size,
      show (Dispatch.idle 8).length=8 from rfl]
    unfold epoch date
    omega
  rw [z,Nat.zero_add] at e
  rw [machine,limit,Rec.split,(Power.setup i _ h).2,program,
    show 192+152*(144+epoch i)=192+152*144+152*epoch i by omega,e]
  exact phase _ 8 (by unfold epoch date;omega)

theorem repeats (j : Nat) : material (j+152)=material j := by
  unfold material Wake.stream
  rw [show (j+152)%152=j%152 by omega]

theorem aligned (i : Nat) (b c h : Bool) (j : Nat) (l : limit (19*i)≤j) :
    machine (19*i) b c h j=material (j-limit 0) := by
  have q := congrFun (exterior (19*i) b c h) (j-limit (19*i))
  rw [drop,Nat.add_sub_of_le l] at q
  rw [q,material,Wake.stream,Wake.stream]
  have e : (j-limit (19*i))%152=(j-limit 0)%152 := by
    unfold limit epoch date Power.start Power.supply Power.length at l ⊢
    omega
  rw [e]

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
