import Rule30.BobbinLogicTailPrimeEpochInfinite
import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
The passive word 40 accepts the long fence of the weighted input stage.
After four overhead pulses, the usual half-epoch plate still writes the
same register. Its output now specifies a further complete 24-tick
operation and two common ticks. The command depends on the incoming
low digit. No raw cell has been reassigned.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Resume
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

variable {x s : Tape} {n i j : Nat} {b : Bool}

def stock (s : Tape) := tape [4,0] (reserve 4 (Half.load s))

def marker := digits "2002020122002122121212202012221212"

private def route : List Hop := [
  ⟨3,[(14,digits "22120121220122021201222012201212121212"),
       (14,digits "1212120202001212120202001220202020202121222021212"),
       (14,digits "0122012212000122012212000122012212002020122012200122012212")],
     digits "200212200021221200212212002122202"⟩,
  ⟨1,[],marker⟩]

theorem path : Trio.Panel fence marker (tape [4,0]) 76 4 := by
  have h : valid marker fence [4,0] route=true := by decide +kernel
  exact Prime.verify h

def command (b : Bool) :=
  if b then digits "020212012122121212120020"
       else digits "222121220122001220122012"

def finish (b : Bool) := command b ++ digits "20"

theorem length (b : Bool) : (command b).length=24 := by cases b <;> rfl

private theorem piece (b : Bool) :
    Crystal.Piece ((stack b.toNat).reverse++marker)
      (lead++(front b++finish b)) 14 6248 := by
  cases b <;> exact Crystal.piece (l:=12) (by decide) (by decide +kernel)

/-- One warm-up, independent of the weighted count. -/
theorem clocked (hn : 2≤n) (h : Future x n ((stack (2*i+b.toNat)).reverse++fence))
    (d : drop x n=stock s) :
    Future (steps x 55) (n+90) (line clock i (front b++finish b)) ∧
    drop (steps x 55) (n+90)=s := by
  obtain ⟨a,f⟩ := Live.split h
  rw [At,stack,train_size] at a
  rw [stack,train_size] at f
  obtain ⟨p,q,r⟩ := Weight.Six.carry path hn a ⟨f⟩ d
  have e := Epoch.apply (c:=clock) Half.regular rfl rfl (piece b)
    (by omega) (Epoch.input p q) r
  rw [←steps_add,Nat.add_assoc n] at e
  exact e

private def rest (b : Bool) :=
  if b then digits "12121212002020" else digits "12122012200122012201220"

private theorem previous (h : Future x n (line clock i (front b++finish b))) :
    Future x n (line clock i (Half.tail b)) := by
  rw [show front b++finish b=Half.tail b++rest b by cases b <;> rfl,
    line,Crystal.film,←List.append_assoc] at h
  exact (divide h).1

/-- The full prefix on all earlier visits, the live release and its next command. -/
theorem contact (hn : 2≤n) (h : Future x n ((stack (2*i+b.toNat)).reverse++fence))
    (d : drop x n=stock s) :
    (∀j<i, drop (steps x (63+24*j)) (n+90)=stored j true s) ∧
    drop (steps x (63+24*i)) (n+90)=stored i b s ∧
    Future (steps x (63+24*i)) (n+90) (finish b) := by
  obtain ⟨u,p⟩ := clocked hn h d
  have a := previous u
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [show 63+24*j=55+(24*j+8) by omega,steps_add,idle a hj,p]
  · rw [show 63+24*i=55+(24*i+8) by omega,steps_add,write a,p]
  have w : Future (steps (steps x 55) (24*i)) (n+90) (front b++finish b) := release u
  have v := (divide w).2
  rw [show (front b).length=8 by cases b <;> rfl,←steps_add,←steps_add,
    show 55+(24*i+8)=63+24*i by omega] at v
  exact v

def act (b : Bool) (s : Tape) := fillTrace (command b).reverse s
def test (s : Tape) := fillTrace (digits "20").reverse s

theorem execute (h : Future x n (finish b)) :
    drop (steps x 24) n=act b (drop x n) ∧
    drop (steps x 26) n=test (drop (steps x 24) n) := by
  obtain ⟨p,q⟩ := divide h
  rw [Future,length] at p
  rw [length] at q
  have r : trace (steps (steps x 24) 2) n 2=(digits "20").reverse := q
  exact ⟨by rw [Repeat.before,p,act],
    by rw [show 26=24+2 by rfl,steps_add,Repeat.before,r,test]⟩

end Field.Pair.Prime.Epoch.Half.Memory.Resume
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
