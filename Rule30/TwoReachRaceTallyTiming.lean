import Rule30.TwoReachRaceTallyStrip

/-!
The tap register is still correct at the final arithmetic tick.
A one-pass-later reference identifies the unaffected part of the
strip through the signed write. The ordinary cone suffices below it.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open DoubleTape
open Receiver.Socket
open Ruler (frame)

private def delay (x : Row) (n : Nat) : Row :=
  fun j => if j<184 then inlet x j else Direction.loadCount (n+1) false true false j

private theorem waiting (x : Row) (n : Nat) :
    Direction.Timer (delay x n) (n+1) false true false := Direction.Timer.load ..

variable {b : Setup} {x : Row} {k z n t m : Nat}

private theorem hold (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size n) x)
    (ht : t=129280*n+5922) (j : Int) (hi : j<182) :
    frame (inlet x) t j=frame (delay x n) t j := by
  have tap := Equipped.tap a
  cases n with
  | zero =>
    rw [show t=5922 by omega,common tap r _ (by omega)]
    symm
    apply Transfer.unaltered (waiting x 0) (timer x) (by omega) _ _ (by decide) _ hi
    intro i lo
    by_cases low : i<184
    · exact (if_pos low).trans (if_pos low).symm
    exact ((waiting x 0).2 _ (by omega) lo).trans ((timer x).2 _ (by omega) lo).symm
  | succ n =>
    symm
    apply Transfer.unaltered (waiting x (n+1)) (tap.timer r) (by omega) _ _ (by omega) _ hi
    intro i lo
    by_cases low : i<184
    · exact if_pos low
    exact ((waiting x (n+1)).2 _ (by omega) lo).trans (tap.input _ (by omega) lo).symm

private theorem delayed (a : Packed b x k z)
    (ht : t≤129280*n+5922) (j : Int) (lo : b.ray k≤j) (hi : j<201) :
    frame (delay x n) t j=frame (b.phase z) t j := by
  let y := Feedback.Five.Arrival.upper x false true false
  have high (i : Int) (l : 184≤i) : y i=Direction.prepared false true false i :=
    if_neg (by omega)
  have same (i : Int) (l : -1≤i) :
      shift y 201 i=shift (Direction.prepared false true false) 201 i :=
    high _ (by omega)
  have g := Direction.prepared.edge false true false
  have u : Rightmost (shift y 201) (stock 820) (-1) :=
    ⟨by rw [same _ (by decide)];exact g.1,
      fun i h => (same i (by omega)).trans (g.2 _ h)⟩
  have eq (i : Int) (l : i<201) : delay x n i=y i := by
    by_cases low : i<184
    · exact (if_pos low).trans (if_pos low).symm
    exact ((waiting x n).2 i (by omega) l).trans (high i (by omega)).symm
  exact ((waiting x n).1.sameLower u eq t (by unfold Direction.count;omega) j hi).trans
    (Ruler.same a.control _ _ lo)

theorem Packed.through (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size n) x)
    (j : Int) (lo : b.ray k≤j) (hi : j<182) :
    frame (inlet x) (129280*n+5922) j=frame (b.phase z) (129280*n+5922) j :=
  (hold a r rfl _ hi).trans (delayed a (Nat.le_refl _) _ lo (by omega))

theorem Packed.last (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size (b.mult*n)) x) (le : m≤n)
    (j : Int) (lo : b.ray k≤j) (hi : j<b.start) :
    frame (inlet x) (b.step*m+(5930+8*b.width)) j=
      frame (b.phase (z+m)) (5930+8*b.width) j := by
  have d : b.step*m=129280*(b.mult*m) := Nat.mul_assoc _ _ _
  have e : b.phase (z+m)=frame (b.phase z) (b.step*m) := by
    rw [Setup.phase,Nat.mul_add,Ruler.add];rfl
  rw [e,←Ruler.add]
  rcases Nat.eq_or_lt_of_le le with equal|lt
  · subst m
    rw [d,show 129280*(b.mult*n)+(5930+8*b.width)=
      129280*(b.mult*n)+5922+(8+8*b.width) by omega,Ruler.add,Ruler.add (b.phase z)]
    apply light_cone
    intro i h l
    exact a.through r _ (by omega) (by unfold Setup.start Transfer.floorRay at hi;omega)
  have l := Nat.mul_lt_mul_of_pos_left lt (Transfer.scale.pos b.width)
  change b.mult*m<b.mult*n at l
  rw [d,show 129280*(b.mult*m)+(5930+8*b.width)=
    129280*(b.mult*m)+5922+(8+8*b.width) by omega,Ruler.add,Ruler.add (b.phase z)]
  apply light_cone
  intro i h u
  exact a.trace r (by omega) _ (by omega) (by unfold Setup.start Transfer.floorRay at hi;omega)

theorem Packed.read (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size (b.mult*n)) x) (le : m≤n)
    (u : Nat) (early : u≤5911) :
    b.read k u (frame (inlet x) (b.step*m+u))=(z+m)%2^(k+1) := by
  apply b.decoded
  intro i l
  rw [Setup.phase,Nat.mul_add,←Ruler.add,Nat.add_assoc,Ruler.add b.origin]
  have d : b.step*m=129280*(b.mult*m) := Nat.mul_assoc _ _ _
  have h := (b.limit i).2
  unfold Setup.start Transfer.floorRay at h
  have g := Nat.mul_le_mul_left b.mult le
  rw [d]
  by_cases small : u<5910
  · exact a.trace r (by omega) _ (b.ordered l) (by omega)
  rw [show 129280*(b.mult*m)+u=129280*(b.mult*m)+5909+(u-5909) by omega,
    Ruler.add,Ruler.add (frame b.origin _) _ (u-5909)]
  exact light_cone (fun _ bot top => a.trace r (by omega) _
    (Int.le_trans (b.ordered l) (by omega)) (by omega))

theorem Packed.read_last (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size (b.mult*n)) x) (le : m≤n) :
    b.read k (5930+8*b.width) (frame (inlet x) (b.step*m+(5930+8*b.width)))=
      (z+m)%2^(k+1) :=
  b.decoded fun i h => a.last r le _ (b.ordered h) (b.limit i).2

end Rule30.Two.Reach.Race.Timed
