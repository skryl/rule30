import Rule30.DoubleRelayBobbinTrackLatchDuoRead

/-! Modulo seven, each prefixed X letter has zero mass. The original
and the literal Walker clocks therefore both read five at every complete
X-generation boundary, independently of the input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word line cursor)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
set_option Elab.async false

variable {P v : Word} {H : Prop}

def weight (p : Nat) := [5,5,0,0,5,0,0,0][p]?.getD 0

theorem long (P : Word) :
    Queue.body (P.flatMap heavy ++ ending)%7=(3*P.length+5)%7 := by
  induction P with
  | nil => decide +kernel
  | cons b P ih =>
    rw [List.flatMap_cons,List.append_assoc,Queue.append,List.length_cons,Nat.add_mod,
      Nat.mul_mod,TrackClock.eight,ih]
    have a : Queue.body (heavy b)%7=3 := by cases b <;> decide +kernel
    rw [a]
    omega

theorem mass (t : Tuned P) (i : Nat) :
    Queue.body ((program P).rules (cursor (program P) i))%7=weight (i%8) := by
  have a : Queue.body (P.flatMap heavy ++ ending)%7=0 := by
    rw [long]
    unfold Tuned at t
    omega
  have extract (r : Fin (program P).size) :
      (program P).rules r=(List.ofFn (program P).rules)[r.val]?.getD [] := by
    rw [List.getElem?_ofFn,dif_pos r.isLt];rfl
  rw [extract,rules]
  change Queue.body ((_ : List Word)[i%8]?.getD [])%7=_
  have y : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by omega
  rcases y with z|z|z|z|z|z|z|z <;> rw [z]
  · change Queue.body ([false,false,true,false,false,false,false,false,false,false,false,false] ++ Z 8)%7=5
    decide +kernel
  · change Queue.body ([false,false,false,true,false,false,false,false,false,false,false,false] ++ Z 8)%7=5
    decide +kernel
  · change Queue.body (Z 16 ++ Weave.letter false)%7=0;decide +kernel
  · change Queue.body (Z 16 ++ Weave.letter true)%7=0;decide +kernel
  · change Queue.body ending%7=5;decide +kernel
  · exact a
  · rfl
  · rfl

theorem tape_mass (v : Word) : Queue.body (tape v)%7=0 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [encode,List.flatMap_cons,←encode,Queue.append,Nat.add_mod,Nat.mul_mod,ih]
    have a : Queue.body (Z 16 ++ Weave.letter b)%7=0 := by cases b <;> decide +kernel
    rw [a,Nat.mul_zero]

theorem period (t : Tuned P) : (Queue.panel (program P)).P%7=4 := by
  rw [clock_size P t,show 384*P.length+476=3*(128*P.length+158)+2 by omega,
    Nat.pow_add,Nat.mul_mod,TrackClock.eight]

theorem dilation (v : Word) : 2^((tape v).length+1)%7=2 := by
  rw [size,show 24*v.length=3*(8*v.length) by omega,Nat.pow_succ,Nat.mul_mod,TrackClock.eight]

theorem age (t : Tuned P) (v : Word) :
    TrackOrigin.age (program P) (tape v)%7=2 := by
  rw [TrackOrigin.age,TrackOrigin.scale,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_mod,
    Nat.mul_mod,Nat.mul_mod (2^_),dilation,period t,Nat.add_mod (Queue.body _),tape_mass]

theorem raw_date (t : Tuned P) (h : Emitter P v H) (i : Nat) :
    TrackClock.strobes (program P) (tape v) i%7=(5+4*Queue.body (expanded P v i))%7 := by
  have a := (Walker.follows _ _ _ (live h i)).1
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul] at a
  have b := congrArg (·%7) a
  dsimp only at b
  rw [Nat.mul_mod,TrackClock.eight,Nat.one_mul,Nat.mod_mod,Nat.add_mod,
    Nat.add_mod (Queue.body _),tape_mass] at b
  rw [TrackClock.strobes,Walker.time,Nat.mul_mod,period t,TrackClock.headSkip]
  have := TrackClock.eight i
  unfold expanded
  omega

def factor (lit : Bool) := if lit then 1 else 4

theorem date (t : Tuned P) (h : Emitter P v H) (lit : Bool) (d i : Nat) :
    arrival P v lit d i%7=(d+5+factor lit*Queue.body (expanded P v i))%7 := by
  cases lit
  · change (d+TrackClock.strobes (program P) (tape v) i)%7=(d+5+4*_)%7
    have := raw_date t h i
    omega
  change (d+TrackOrigin.dates (program P) (tape v) i)%7=(d+5+1*_)%7
  rw [TrackOrigin.date (live h i),Nat.add_mod,Nat.add_mod (TrackOrigin.age _ _),
    age t,Nat.mul_mod,dilation,raw_date t h]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
