import Rule30.DoubleTapeProbeQuiet
import Rule30.DoubleTapeProbeMount
import Rule30.TwoFiveFromRayEdit

/-! A stationary detector connected to the actual carry wire
between a retained low digit and high bit. The inverse fills the
high bit and lower program independently of the eastern input. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor
open Ruler Two.Feedback
open Five (Device)
set_option Elab.async false

def tick (m : Nat) := duration m+16
def test (m : Nat) := duration m+17
def base (d : Digit) (m : Nat) (p : Device) :=
  Five.FromRay.load (Bank.init false d false (m+1)) (-9) (test m) p
def top (d : Digit) (m : Nat) (p : Device) := base d m p (-10)
def join (d : Digit) (m : Nat) (p : Device) (y : Row) : Row := fun j =>
  if j<11 then base d m p j else y j
def source (d : Digit) (m n : Nat) (p : Device) :=
  join d m p (row (fun _ => false) false n)
def site (m : Nat) (p : Device) := Five.FromRay.distance (-9) (test m) p
def place (x : Row) (m : Nat) (p : Device) := Five.FromRay.board x (-9) (test m) p
def date (m : Nat) (p : Device) := Five.Receiver.date (test m) p
def lowOut (d : Digit) (m n : Nat) := turn (sub d m) (decide (m=n))
def bitOut (d : Digit) (m n : Nat) := decide ((lowOut d m n).val=0)

structure Loaded (x : Row) (d : Digit) (m n : Nat) (p : Device) : Prop where
  ready : Ready x false d (top d m p) n
  fixed : ∀ j<11, x j=base d m p j

variable {x y : Row} {d : Digit} {m n i : Nat} {p : Device}

theorem base.ready (d : Digit) (m : Nat) (p : Device) :
    Ready (base d m p) false d (top d m p) (m+1) := by
  have a := init.ready false d false (m+1)
  have e (j : Int) (lo : -9≤j) :
      base d m p j=init false d false (m+1) j := Five.FromRay.high _ _ _ _ _ lo
  refine ⟨a.1.same (fun _ _ => e _ (by omega)),?_⟩
  intro j hi
  by_cases z : j=0
  · subst j
    exact ((show ∀ k : Digit, ∀ b, (code false k b).testBit 0=b by decide) d _).symm
  rw [e _ (by omega),a.2 j hi]
  exact (show ∀ k : Digit, ∀ b, ∀ t : Fin 8, t.val≠0 →
    (code false k false).testBit t.val=(code false k b).testBit t.val
    by decide +kernel) d _ ⟨j,hi⟩ z

theorem join.loaded (d : Digit) (m : Nat) (p : Device) (h : Stored y false n) :
    Loaded (join d m p y) d m n p := by
  have a := base.ready d m p
  have eq : high (join d m p y)=high y := by
    funext j
    rw [high,high]
    split
    · rfl
    rw [join,if_neg (by omega)]
  refine ⟨⟨⟨?_,eq.symm ▸ h.2⟩,?_⟩,fun _ hi => if_pos hi⟩
  · intro i hi
    exact (if_pos (by omega)).trans (a.1.1 i hi)
  intro i hi
  exact (if_pos (by omega)).trans (a.2 i hi)

theorem source.loaded (d : Digit) (m n : Nat) (p : Device) :
    Loaded (source d m n p) d m n p := join.loaded d m p (row.stored ..)

theorem Loaded.good (h : Loaded x d m n p) (le : m≤n) :
    Five.FromRay.Good x (-9) (test m) p :=
  (Five.FromRay.default_good (init false d false (m+1)) (-9) (test m) p).other
    (h.ready.safe (base.ready ..) le (Nat.le_succ m) h.fixed)

theorem Loaded.signal (h : Loaded x d m n p) (le : m≤n) :
    value (frame x (tick m))=(lowOut d m n).val ∧
    frame x (test m) (-9)=bitOut d m n := by
  have a := (h.ready.low.visit le).2.2.2
  obtain ⟨_,_,v,_⟩ := h.ready.advance le
  rw [tick,test,Ruler.add,Ruler.add x _ 17]
  refine ⟨a,?_⟩
  rw [show 17=16+1 by decide,Ruler.add _ 16]
  change wire (frame (frame x (duration m)) 16)=_
  rw [wire.zero,a,v.control,Bool.xor_false]
  rfl

theorem physical (x : Row) (m : Nat) (p : Device) (t : Nat) (j : Int) :
    run (place x m p) t (j+↑t+site m p)=frame x t j :=
  Five.FromRay.physical ..

theorem Loaded.pulse (h : Loaded x d m n p) (le : m≤n) (t : Nat) :
    Five.detector.fires (run (place x m p) t) ↔
      t=date m p ∧ p.action (Five.Receiver.result (bitOut d m n))=0 := by
  rw [place,(h.good le).pulse,(h.signal le).2]
  rfl

theorem Loaded.retained (h : Loaded x d m n p) (le : m<n) :
    let z := frame x (tick m)
    let y := frame x (duration (m+1))
    Ready y false (lowOut d m n) (z (-10) ^^ bitOut d m n) (n-(m+1)) := by
  obtain ⟨_,_,v,_⟩ := h.ready.advance (Nat.le_of_lt le)
  rw [show n-m=n-(m+1)+1 by omega] at v
  have a := v.write.2.2
  obtain ⟨q,r⟩ := h.signal (Nat.le_of_lt le)
  rw [tick,Ruler.add] at q
  rw [test,show duration m+17=duration m+16+1 by omega,Ruler.add,Ruler.add x _ 16] at r
  have e : digit (frame (frame x (duration m)) 16)=lowOut d m n := Fin.ext q
  rw [e,show wire (frame (frame x (duration m)) 16)=_ from r,←Ruler.add] at a
  rw [show duration (m+1)=duration m+64640 by unfold duration;omega]
  simpa only [tick,Ruler.add] using a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor
