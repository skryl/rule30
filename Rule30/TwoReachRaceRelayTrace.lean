import Rule30.TwoReachRaceRelayTile

/-!
All three arithmetic observations survive truncation after a
finite continuation. The two branches may share this continuation.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay
open Feedback.Five
open Rotor.Front.Pair.Compass
open DoubleTape.Receiver.Socket
open Routing.Op (LeftEq)

variable {b : Setup} {x y z : Row} {n w : Nat}

theorem trace (s : Track x y (cells b n+w)) (l : LeftEq y (make b n z)) (g : y 1=true) :
    Event b n x := by
  have a : LeftEq y (Velocity.feed (slots n) (socket b z)) := l
  have upper : Track (Velocity.head x) (Velocity.head y) (940*slots n+(7585+16*b.width)) :=
    fun _ hi => Ruler.same s _ _ (by unfold cells;omega)
  have eq (i : Nat) (hi : i≤slots n) :
      Track (checkpoint (Velocity.head x) i) (checkpoint (Velocity.head y) i)
        (7585+16*b.width) :=
    fun _ lo => Ruler.same upper _ _ (by omega)
  have obs := Velocity.all a g
  have sign : x 0=y 0 := s _ (by omega)
  have seen : Velocity.observe x (slots n) := by
    intro i lo hi
    rw [sign]
    exact (obs i lo hi).copy fun _ hj => eq i hi _ (by omega)
  refine ⟨seen,?_⟩
  have p := installed (Velocity.route (positive n) a g).2
  have u : Bank (enter n x) b.d b.ds := fun j lo hi =>
    (eq _ (Nat.le_refl _) j (by unfold Transfer.width at lo;unfold Setup.width;omega)).trans
      (p j lo hi)
  have r := seen _ (positive n) (Nat.le_refl _)
  cases h : x 0 with
  | false =>
    rw [h] at r
    exact u.direct r
  | true =>
    rw [h] at r
    exact idle u.installed ((Arrival.Equipped.tap u).timer (n:=n) r)

def updated (b : Setup) (n : Nat) (x : Row) :=
  Transfer.closing (Arrival.inlet (enter n x)) b.width

theorem Event.zero (a : Event b n x) :
    Ruler.frame (Arrival.inlet (enter n x)) 5911 200=enter n x 3 := by
  have d := (a.1 _ (positive n) (Nat.le_refl _)).zero
  rw [a.2.2.1,enter,d]
  cases x 0 <;> simp [Velocity.magnitude,(Nat.ne_of_gt (positive n))]

theorem Event.write (a : Event b n x) :
    updated b n x+4^(b.width+1)*((tile b n).exit x 0).toNat=
      b.value+(!x 0).toNat := by
  have h := a.2.2.2.2.2.1
  rw [Guarded.Tile.exit,show (tile b n).ticks=ticks b n by rfl,
    show (tile b n).cells=cells b n by rfl,aligned,sent,Rotor.Front.shift,Int.zero_add]
  rw [Transfer.overflow,DoubleTape.Direction.Cascade.last,←Ruler.add] at h
  exact h

end Rule30.Two.Reach.Race.Timed.Relay
