import Rule30.DoubleRelayBobbinTrackLatchAdjacent
import Rule30.DoubleRelayBobbinTrackLatchCost
import Rule30.TrackChimeMeter

/-! Modulo seven, an entire eight-letter payload record contributes
six independently of which bit it encodes. Thus all eight phase
weights are fixed for the script table. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word cursor)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def Tuned (P : Word) := P.length%7=3

theorem tune_of {α : Type} (a : Alphabet α) (c : Controller α)
    (h : (enlarge a).size c=12885098496) : Tuned (strip a c) := by
  have e := strip_length a c
  unfold Tuned
  omega

theorem tuned : Tuned Script.P :=
  tune_of Script.alphabet Script.controller Script.header_length

theorem clock_size (P : Word) :
    (Queue.panel (table P)).P=2^(192*P.length+284) := by
  have y : Queue.widths (table P)=
      ((List.ofFn (table P).rules).map List.length).map (fun n => 3*n-2) := by
    simp only [Queue.widths,TrackChime.bits];rfl
  have a : Queue.width (table P)=24*P.length+35 := by
    rw [Queue.width,y,lengths]
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil]
    simp only [show Nat.max=(Max.max : Nat → Nat → Nat) from rfl]
    omega
  change 2*2^((Queue.data (table P)).length+2-3)*2^4=_
  rw [←Nat.pow_succ',←Nat.pow_add,Rotor.Front.Pair.Compass.Queue.length,a,
    show (table P).size=8 from rfl]
  congr 1
  omega

theorem scale (P : Word) : (Queue.panel (table P)).P%7=4 := by
  rw [clock_size,show 192*P.length+284=3*(64*P.length+94)+2 by omega,
    Nat.pow_add,Nat.mul_mod,TrackClock.eight]

theorem long (P : Word) :
    Queue.body (P.flatMap Shape.bit ++ suffix)%7=(6*P.length+1)%7 := by
  induction P with
  | nil => decide +kernel
  | cons b P ih =>
    rw [List.flatMap_cons,List.append_assoc,Rotor.Front.Pair.Compass.Queue.append,
      List.length_cons,Nat.add_mod,Nat.mul_mod,TrackClock.eight,ih]
    have a : Queue.body (Shape.bit b)%7=6 := by cases b <;> decide +kernel
    rw [a]
    omega

def weight (p : Nat) := [1,1,6,6,1,5,0,0][p]?.getD 0

theorem mass {P : Word} (t : Tuned P) (i : Nat) :
    Queue.body ((table P).rules (cursor (table P) i))%7=weight (i%8) := by
  have a : Queue.body (P.flatMap Shape.bit ++ suffix)%7=5 := by
    rw [long]
    unfold Tuned at t
    omega
  have extract (r : Fin (table P).size) :
      (table P).rules r=(List.ofFn (table P).rules)[r.val]?.getD [] := by
    rw [List.getElem?_ofFn,dif_pos r.isLt];rfl
  rw [extract,rules]
  change Queue.body ((_ : List Word)[i%8]?.getD [])%7=_
  have y : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by omega
  rcases y with z|z|z|z|z|z|z|z <;> rw [z]
  · change Queue.body [false,false,true,false,false,false,false,false,false,false,false,false]%7=1;decide +kernel
  · change Queue.body [false,false,false,true,false,false,false,false,false,false,false,false]%7=1;decide +kernel
  · change Queue.body [true,false,false,false,false,false,false,false]%7=6;decide +kernel
  · change Queue.body [false,true,false,false,false,false,false,false]%7=6;decide +kernel
  · change Queue.body suffix%7=1;decide +kernel
  · exact a
  · rfl
  · rfl

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
