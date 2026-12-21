import Rule30.GridRevisitMajorityHigherBand
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialBits

/-!
A terminal pulse gives a generated raw bit immediately beside an independent 48-tick phase memory. The memory experiences precisely as many full periods as there were quotient pulses.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever
open Field.Crystal

def word : Nat := 0x13f3
def wave := digits "220201222120001212020122000212201212121220000212"
def pilot := wave ++ wave ++ wave.take 8

def source : Dial.Source :=
  ⟨(wave.drop 8 ++ wave.take 8).reverse,
    by exact ⟨(wave.drop 8 ++ wave.take 8).reverse.take 47,rfl⟩⟩

def load (s : Tape) := Crystal.plate 13 word pilot s

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem order : Steady pulse48.reverse wave.reverse word 13 := by
  apply steady <;> decide +kernel

theorem move (b : Bool) : Piece (front b) pilot 13 word := by
  apply piece (l:=11) <;> cases b <;> decide +kernel

theorem align (i : Nat) :
    film wave.reverse i pilot=pilot ++ (Dial.route source i).reverse := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i+1=1+i by omega,←film_more,film,ih,←List.append_assoc]
    change wave ++ pilot ++ (Dial.route source i).reverse=
      pilot ++ (Twin.train source.word [] (1+i)).reverse
    rw [Nat.add_comm 1 i,append_train,List.reverse_append,←List.append_assoc]
    rfl

theorem transfer (hn : 2≤n) (h : live x n i b) (d : drop x n=load s) :
    drop (steps x (48*i+104)) (n+13)=Dial.applyAt source i s := by
  have q : Window x n 13 word.testBit := by
    intro j hj
    change drop x n j=_
    rw [d,load,Crystal.plate,Rec.concat,if_pos hj]
  have u := Crystal.Piece.lift (move b) order rfl i hn h q
  have f : drop x (n+13)=Repeat.unscan pilot.reverse s := by
    rw [show drop x (n+13)=drop (drop x n) 13 by funext j; simp [drop,Nat.add_assoc],d,load,Crystal.plate,Rec.tail]
  have l : (Dial.route source i).length=48*i := by
    rw [Dial.route,train_len];rfl
  rw [align,Future,List.length_append,List.length_reverse,l,
    show pilot.length=104 by rfl,Nat.add_comm 104,
    List.reverse_append,List.reverse_reverse] at u
  rw [Repeat.before,u,f,fill_append,Repeat.packed]
  rfl

def state (b : Bool) := moves (Range.pack (closeWord 13 word 0 b) 11) (7+b.toNat)

theorem contact (hn : 2≤n) (h : live x n i b) (d : drop x n=load s) :
    steps x (48*i+104) (n+11)=false ∧ steps x (48*i+104) (n+12)=(!b) := by
  have q : Window x n 13 word.testBit := by
    intro j hj
    change drop x n j=_
    rw [d,load,Crystal.plate,Rec.concat,if_pos hj]
  have e : live x n (1*i+0) b := by simpa
  have u := (transport e q (by unfold ready;decide +kernel)).2
  have z := follows hn (start (l:=11) hn u) (7+b.toNat)
  rw [←steps_add,time,show 48*(1*i+0)+(97-b.toNat)+(7+b.toNat)=48*i+104 by
    cases b <;> simp <;> omega] at z
  have r : check (state b) 11 false=true ∧ check (state b) 12 (!b)=true := by
    cases b <;> decide +kernel
  exact ⟨report z (by decide) r.1,report z (by decide) r.2⟩

end Higher.Lever

end Rule30.Grid.Revisit.Majority
