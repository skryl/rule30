import Rule30.GridRevisitMajorityHigherOperand
import Rule30.GridRevisitMajorityHigherTripleOriginal

/-!
Two more eastern cells are forced at the terminal contact.
This short certificate uses the same 13-ray word for either marker.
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

private def guide (b : Bool) := Pick.digits (if b then
  "122212002020012201221212002021212212122120002020122212002020012201221212002021212212122120002020122212122"
  else "12221200202001220122121200202121221212212000202012221200202001220122121200202121221212212000202012221200")

variable {x : Tape} {b : Bool} {n i : Nat}

private theorem endTrace (b : Bool) : Piece (front b) (guide b ++ [cold]) 11 (word % 2^11) := by
  apply piece (l:=9) <;> cases b <;> decide +kernel

theorem guard (hn : 2≤n) (h : live x n i b) (q : Window x n 13 word.testBit) :
    let t := 48*i+(104+b.toNat)
    steps x t (n+9)=false ∧ steps x t (n+10)=false := by
  obtain ⟨a,g⟩ := Live.split h
  rw [At,train_len,show pulse48.reverse.length=48 from rfl,List.length_nil,Nat.add_zero] at a
  rw [train_len,show pulse48.reverse.length=48 from rfl,List.length_nil,Nat.add_zero] at g
  have w : Window (steps x (48*i)) n 11 (word % 2^11).testBit := by
    intro j l
    change drop (steps x _) n j=_
    rw [Repeat.before,a,fillLocalMany (x:=drop x n) (y:=word.testBit) q _ j (by omega),
      order.still _ _ (by omega),Nat.testBit_mod_two_pow]
    simp [l]
  have f := endTrace b hn g w
  rw [←List.reverse_reverse (guide b)] at f
  have u := (Live.split f).2
  rw [List.length_reverse,show (guide b).length=104+b.toNat by cases b <;> rfl,←steps_add] at u
  have s := (future_cons.mp u).1
  rw [show n+11=n+9+2 by omega,Growth.decode] at s
  exact (by decide : ∀a c : Bool,Growth.triple a c=cold → a=false ∧ c=false) _ _ s

theorem skip (k : Nat) : index k≠1 := by
  have z : empty=(0:Nat).testBit := by funext i;simp [empty]
  match k with
  | 0 =>
    have a : Dial.cell source 1 0=true := by
      rw [Dial.cell,Dial.applyAt,z,Repeat.many_ok];decide +kernel
    intro e
    have b : Dial.cell source 1 0=false :=
      Dial.low source 0 0 (by change 0<index 0;omega)
    exact Bool.noConfusion (a.symm.trans b)
  | 1 =>
    have a : Dial.cell source 2 1=false := by
      rw [Dial.cell,Dial.applyAt,z,Repeat.many_ok];decide +kernel
    intro e
    have b : Dial.cell source 2 (index 1)=true := Dial.high source 1
    rw [e,a] at b
    contradiction
  | k+2 =>
    have a := (room (k+2)).1
    omega

end Higher.Lever

end Rule30.Grid.Revisit.Majority
