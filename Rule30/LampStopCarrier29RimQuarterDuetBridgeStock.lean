import Rule30.LampStopCarrier29RimQuarterDuetBridgeBank

/-! Iteration without a last bank. The common material is the unique fixed
point of the phase-zero installation. Computing any particular ray needs
only a finite prefix of it. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine West preload)

def Agree (s t : RingScan.Tape) (m : Nat) := ∀i<m,s i=t i

variable {s t : RingScan.Tape} {m : Nat}

theorem Agree.undo (e : Agree s t m) (v : Trace) :
    Agree (preload v s) (preload v t) m := Zero.Cycle.undo e v.reverse

theorem Agree.join (e : Agree s t m) (w : RingScan.Tape) (l : Nat) :
    Agree (Rec.concat w l s) (Rec.concat w l t) (l+m) := Flip.Reset.joinLocal e w l

theorem Agree.prep (e : Agree s t m) (w l : Nat) (v : Trace) :
    Agree (Rearm.prep w l v s) (Rearm.prep w l v t) (l+m) :=
  (e.undo v).join w.testBit l

theorem Agree.add (e : Agree s t m) (b : Bool) :
    Agree ((Rearm.Op.add b).slot s) ((Rearm.Op.add b).slot t) (715+m) :=
  e.prep _ _ _

theorem Agree.adjust (e : Agree s t m) (a : Bank) :
    Agree ((Pair.Twist.Sense.adjustment a).install s)
      ((Pair.Twist.Sense.adjustment a).install t) (1430*a.length+m) := by
  induction a with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];exact e
  | cons c a ih =>
    rw [List.length_cons,show 1430*(a.length+1)+m=715+(715+(1430*a.length+m)) by omega]
    exact (ih.add c.2).add c.1

theorem Agree.pieces (e : Agree s t m) (v : List Pair.Twist.Piece) (p : Nat) :
    Agree (Pair.Twist.Sense.place v p s)
      (Pair.Twist.Sense.place v p t) (Pair.Twist.extent v+m) := by
  induction v generalizing p with
  | nil => rw [Pair.Twist.extent,Nat.zero_add];exact e
  | cons c v ih =>
    rw [Pair.Twist.extent,Nat.add_assoc]
    exact (ih _).join _ _

theorem Agree.body (e : Agree s t m) (a : Bank) :
    Agree (Return.body a s) (Return.body a t) (914+3918*a.length+m) := by
  have f := ((e.undo (Rearm.carrier 0 (29*a.length))).add true).adjust a
  have g := (f.undo (Rearm.carrier (Pair.Twist.Sense.shiftBy a)
    (Pair.Twist.Sense.untilRelease a))).pieces (Pair.Twist.Sense.path a) 0
  rw [Pair.Twist.Sense.extent_path,show 199+2488*a.length+(1430*a.length+(715+m))=
      914+3918*a.length+m by omega] at g
  exact g

theorem Agree.sensor (e : Agree s t m) (d : Bool) :
    Agree (Sensor.install false d 0 s) (Sensor.install false d 0 t) (11+m) :=
  (e.prep _ _ _).undo _

theorem Agree.mounted (e : Agree s t m) (d : Bool) :
    Agree (mount d s) (mount d t) (9717+m) := by
  rw [show 9717+m=5005+(4214+(498+m)) by omega]
  exact ((e.join _ 498).join _ 4214).join _ 5005

theorem Agree.stage (e : Agree s t m) (d : Bool) (a : Bank) :
    Agree (place d a s) (place d a t) (span a+m) := by
  have r := (((e.body (expand a)).prep plate 199 lead).sensor d).mounted d
  rw [width,show 9717+(11+(199+(914+3918*(8*a.length)+m)))=span a+m by
    unfold span;omega] at r
  exact r

/-- The rightmost 9,927 rays are independent of both fresh banks and
the entire continuation. They end with the 199-ray transfer plate. -/
theorem fixedContact (d : Bool) (a b : Bank) (s t : RingScan.Tape) :
    Agree (place d a s) (place d b t) 9927 := by
  have e : Agree (Return.body (expand a) s) (Return.body (expand b) t) 0 :=
    fun i h => by omega
  exact ((e.prep plate 199 lead).sensor d).mounted d

def finite (a : Bank) : Nat → RingScan.Tape → RingScan.Tape
  | 0, s => s
  | j+1, s => place false a (finite a j s)

def stock (a : Bank) : RingScan.Tape :=
  fun i => finite a (i+1) (fun _ => false) i

theorem stable (a : Bank) (s t : RingScan.Tape) (j k : Nat) (l : j≤k) :
    Agree (finite a j s) (finite a k t) (span a*j) := by
  induction j generalizing k with
  | zero =>
    intro i h
    rw [Nat.mul_zero] at h
    omega
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.mul_succ,Nat.add_comm (span a*j)]
      exact (ih k (by omega)).stage false a

theorem enough (a : Bank) (s : RingScan.Tape) (j : Nat) :
    Agree (finite a j s) (stock a) (span a*j) := by
  intro i h
  by_cases l : j≤i+1
  · exact stable a _ _ _ _ l i h
  have p : 1≤span a := by unfold span;omega
  have u := Nat.mul_le_mul_right (i+1) p
  rw [Nat.one_mul] at u
  exact (stable a _ _ (i+1) j (by omega) i (by omega)).symm

theorem replenish (a : Bank) : stock a=place false a (stock a) := by
  funext i
  have p : 1≤span a := by unfold span;omega
  have u := Nat.mul_le_mul_right i p
  rw [Nat.one_mul] at u
  exact ((enough a (fun _ => false) i).stage false a) i (by omega)

theorem unique (a : Bank) (s : RingScan.Tape) (h : s=place false a s) :
    s=stock a := by
  have q (j : Nat) : finite a j s=s := by
    induction j with
    | zero => rfl
    | succ j ih => rw [finite,ih,←h]
  funext i
  have p : 1≤span a := by unfold span;omega
  have u := Nat.mul_le_mul_right (i+1) p
  rw [Nat.one_mul] at u
  have e := enough a s (i+1) i (by omega)
  rwa [q] at e

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
