import Rule30.DoubleRelayBobbinTrackLatchSpanArrival

/-! Three consecutive highs with the same time modulo seven characterize
halting. With delay divisible by seven all three can be required to
have residue five, on either the literal or the prepared orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Span
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {P v : Word} {H : Prop} {d i : Nat}

theorem zero (h : Emitter P v H) (s : iterateSource CTS.next (initial P v) i=seed P) :
    Queue.body (expanded P v (rank P v i))%7=0 := by
  have f : i%8=0 := by rw [←Clock.phase h i,s];rfl
  have z : original P v i=Weave.input [false] := congrArg CTS.Config.tape s
  rw [retained h,z,shift _ (i:=i) (j:=0) (by omega)]
  exact tape_mass [false]

theorem chain (s : iterateSource CTS.next (initial P v) i=seed P) :
    Bell.Adj (initial P v) i (i+10) ∧ Bell.Adj (initial P v) (i+10) (i+20) := by
  have a (j : Nat) : High (initial P v) (i+j) ↔ j%40=0 ∨ j%40=10 ∨ j%40=20 ∨ j%40=34 := by
    rw [High,Code.plus,s,←high_iff P];rfl
  have b := Latch.sample P s
  refine ⟨⟨b.1,b.2.1,by omega,?_⟩,⟨b.2.1,b.2.2,by omega,?_⟩⟩ <;>
    intro j l r <;> rw [show j=i+(j-i) by omega,a] <;> omega

theorem terminal (t : Bell.Tuned P) (h : Emitter P v H)
    (s : iterateSource CTS.next (initial P v) i=seed P) (lit : Bool) (d : Nat) :
    let y := mark P v lit d
    TrackTriplet.close (pulses P v lit d) (y i) (y (i+10)) (y (i+20)) ∧
      y i%7=(d+5)%7 ∧ y (i+10)%7=(d+5)%7 ∧ y (i+20)%7=(d+5)%7 := by
  have f : i%8=0 := by rw [←Clock.phase h i,s];rfl
  obtain ⟨a,b⟩ := chain s
  have u := (coincidence t h a lit d).mpr (by
    rw [f,Nat.add_sub_cancel_left];unfold tone extra weight;decide +kernel)
  have y := (coincidence t h b lit d).mpr (by
    rw [show (i+10)%8=2 by omega,show i+20-(i+10)=10 by omega]
    unfold tone extra weight;decide +kernel)
  have z : mark P v lit d i%7=(d+5)%7 := by
    rw [mark,date t h,Nat.add_mod,Nat.mul_mod,zero h s,Nat.mul_zero,Nat.add_zero,Nat.mod_mod]
  exact ⟨⟨(heard h lit d _ _).mpr a,(heard h lit d _ _).mpr b⟩,z,u.symm.trans z,
    y.symm.trans (u.symm.trans z)⟩

theorem persists (t : Bell.Tuned P) (h : Emitter P v H) (lit : Bool) (d bound : Nat) :
    (∃a b c,bound≤a ∧ TrackTriplet.close (pulses P v lit d) a b c ∧
      a%7=(d+5)%7 ∧ b%7=(d+5)%7 ∧ c%7=(d+5)%7) ↔ H := by
  constructor
  · rintro ⟨a,b,c,_,r,e,f,g⟩
    exact sound t h (lit:=lit) (d:=d) ⟨a,b,c,r,e.trans f.symm,f.trans g.symm⟩
  intro y
  obtain ⟨i,z⟩ := h.stable y
  exact ⟨_,_,_,Nat.le_trans (by omega) (tick_bound h lit d (i+40*bound)),
    terminal t h (z bound).1 lit d⟩

theorem equal_iff (t : Bell.Tuned P) (h : Emitter P v H) (lit : Bool) (d : Nat) :
    equal_three (pulses P v lit d) ↔ H := by
  refine ⟨sound t h,fun y => ?_⟩
  obtain ⟨a,b,c,_,r,e,f,g⟩ := (persists t h lit d 0).mpr y
  exact ⟨a,b,c,r,e.trans f.symm,f.trans g.symm⟩

theorem lock_iff (t : Bell.Tuned P) (h : Emitter P v H) (lit : Bool) (hd : d%7=0) :
    locked (pulses P v lit d) ↔ H := by
  have a := persists t h lit d 0
  simpa only [show (d+5)%7=5 by omega,Nat.zero_le,true_and,locked] using a

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem script (lit : Bool) (d : Nat) :
    equal_three (pulses Script.P (Script.word q s) lit d) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  equal_iff Bell.tuned (Script.correct q s) lit d

theorem scriptLock (lit : Bool) {d : Nat} (hd : d%7=0) :
    locked (pulses Script.P (Script.word q s) lit d) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  lock_iff Bell.tuned (Script.correct q s) lit hd

end Rule30.DoubleRelay.Bobbin.Track.Latch.Span
