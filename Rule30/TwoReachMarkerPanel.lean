import Rule30.TwoReachMarkerSteer
import Rule30.TwoReachFinish

/-!
A reusable five-packet output. A following program, arbitrary
continuation row and arbitrary input packet may be chosen before
either operand. With separated loading, the entire finite command
region still has independent input bands.
-/
namespace Rule30.Two.Reach.Marker.Panel
open Feedback.Five (Device State eval packet Held)
open Feedback.Five
open Feedback.Five.Serial (Input words)
open Register (Reg Test Map encode)
open First

def tokens (a : Bool) (f : Input) (n : Nat) :=
  if a then Serial.program f n else words f n

def panel (a : Bool) (f : Input) (n : Nat) := Race.Station.load (tokens a f n)

theorem action (a : Bool) (f : Input) (n : Nat) (s : State) :
    (panel a f n).action s=eval (words f n) s := by
  rw [panel,(Race.Station.loaded _).2,tokens]
  split
  · exact Serial.semantic _ _ _
  rfl

theorem length (a : Bool) (f : Input) (n : Nat) :
    (panel a f n).cost=3*position a n := by
  rw [panel,(Race.Station.loaded _).1,tokens,position]
  split
  · rw [Serial.length]
  rw [Dense.words_length]

theorem load (w : List Bool) (z : Row) :
    Feedback.Control.Dense.load (Race.Station.load w).tape z=Feedback.Five.load w z := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Race.Station.load,Device.seq,Device.tape_append,ih]
    rfl

theorem pass (a : Bool) (f : Input) (n : Nat) (s : State) (d : Device) (z : Row) :
    let t := panel a f n
    d.Live (Recurrent.frame (High.Finish.slot (t.seq d) s z) (3*position a n)) z
      (eval (words f n) s) := by
  have h := (High.Finish.loaded ((panel a f n).seq d) s z).split.2
  rw [action,length] at h
  exact h

/-- Everything to the left of the literal bands is fixed by the
continuation, independently of all commands. -/
theorem isolated (f : Input) (n : Nat) (s : State) (d : Device) (z : Row) (i : Int) (h : i<0) :
    High.Finish.slot ((panel true f n).seq d) s z i=
      if i< -57*(Serial.position n:Int) then
        Feedback.Five.load (List.replicate (Serial.position n) false)
          (Feedback.Control.Dense.load d.tape z) i
      else Serial.tape f i := by
  have b := (High.Finish.loaded ((panel true f n).seq d) s z).split.1.base i h
  rw [b,panel,tokens,if_pos rfl,load]
  split
  · exact Serial.earlier _ _ _ _ (by assumption)
  exact (Serial.initial _ _ _ _ (by omega) h).symm

def xorGate (a : Bool) (x y n : Nat) := panel a (feed false x y) (duration n)
def choose (a : Bool) (x y n : Nat) := panel a (stream x y) (index n)

theorem carry (a : Bool) {x y n : Nat} (p : x<n) (q : y<n) (u v : Bool) :
    (xorGate a x y n).action (pack u v)=pack u (verdict v x y) :=
  (action _ _ _ _).trans (compare p q u v)

theorem select (a : Bool) {x y n : Nat} (p : x<n) (q : y<n) (v : Bool) :
    (choose a x y n).action (pack v true)=pack true (verdict v x y) := by
  rw [choose,action,shape,compose,header,compare p q]
  rfl

def cycle (a : Bool) (x y n : Nat) :=
  (Device.map beginCycle).seq ((panel a (feed true x y) (5*n)).seq (Device.map endCycle))

theorem controls (a : Bool) {x y n : Nat} (p : x<n) (q : y<n) :
    Register.Controls (cycle a x y n) (decide (y<x)) := by
  intro s
  rw [cycle,Device.apply_seq,Device.apply_seq,Device.apply_map,Device.apply_map,action,
    result _ p q,rotate]

def test (a : Bool) {x y n : Nat} (p : x<n) (q : y<n) : Test :=
  ⟨cycle a x y n,decide (y<x),controls a p q⟩

theorem available (a : Bool) {x y n : Nat} (p : x<n) (q : y<n) (f : Map) (s : Reg) :
    (High.Finish.gate (test a p q) f).action (encode s)=encode (if y<x then f s else s) := by
  rw [High.Finish.response]
  simp [test]

theorem price (a : Bool) {x y n : Nat} (p : x<n) (q : y<n) (f : Map) :
    (High.Finish.gate (test a p q) f).cost=100+9*position a (5*n) := by
  rw [High.Finish.cost,show (test a p q).device=cycle a x y n by rfl,
    cycle,Device.cost_seq,Device.cost_map,Device.cost_seq,
    length,Device.cost_map]
  omega

end Rule30.Two.Reach.Marker.Panel
