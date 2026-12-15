import Rule30.TwoFiveZeroCone
import Rule30.TwoFiveFromRayEdit

/-!
One controller per requested command index. The geometric input n
enters solely as the position of a single cleared site. For every
n at least that index, the physical zero wire simultaneously controls
a signed increment and the initial state of any five-state device.
-/
namespace Rule30.Two.Feedback.Five.ZeroPort
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass (stock)
open Ruler (frame)
open Direction (prepared loadCount)
open ZeroCone (test tap)

def endpoint (n : Nat) := rightCell 201 (Direction.count n)

def template (m : Nat) (d : Device) :=
  FromRay.load (prepared true true false) 184 (tap m) d

def core (m n : Nat) (d : Device) := clear (template m d) (endpoint n)

def board (m n : Nat) (d : Device) := FromRay.board (core m n d) 184 (tap m) d
def distance (m : Nat) (d : Device) := FromRay.distance 184 (tap m) d
def mark (m n : Nat) (d : Device) := endpoint n+distance m d
def zeroWire (m : Nat) (d : Device) : Int := 200+↑(test m)+distance m d
def intervention (m n : Nat) (d : Device) :=
  Recurrent.toggle (run (board m n d) (test m)) (zeroWire m d)

theorem shape (n : Nat) : endpoint n=5521+116352*↑n := by
  unfold endpoint rightCell Direction.count
  omega

theorem high (m n : Nat) (d : Device) (i : Int) (hi : 184≤i) :
    core m n d i=loadCount n true true false i := by
  rw [core,clear,template,loadCount,clear,FromRay.load,FromRay.high _ _ _ _ _ hi]
  rfl

theorem live (m n : Nat) (d : Device) : ZeroCone.Live (core m n d) n :=
  (loadCount.ready n true true false).timer.copy (high m n d)

theorem same (m n b : Nat) (d : Device) (i : Int) (hi : i<184) :
    core m n d i=core m b d i := by
  rw [core,core,clear,clear,if_neg (by rw [shape];omega),if_neg (by rw [shape];omega)]

/-- Compare with a geometric mark beyond the entire light cone.
    The template itself is compiled from unmarked periodic stock. -/
theorem initial (m : Nat) (d : Device) :
    FromRay.Good (core m (3*m+1) d) 184 (tap m) d := by
  apply (FromRay.default_good (prepared true true false) 184 (tap m) d).other
  intro i hi
  apply light_cone
  intro j _ top
  exact if_neg (by rw [shape];unfold tap Direction.strike at top;omega : j≠endpoint (3*m+1))

theorem good {m n : Nat} (d : Device) (le : m≤n) :
    FromRay.Good (core m n d) 184 (tap m) d :=
  (initial m d).other (ZeroCone.sealed (live m n d) (live m (3*m+1) d) le (by omega)
    (same m n (3*m+1) d))

theorem background (m n : Nat) (d : Device) :
    board m n d=clear (fun i => template m d (i-distance m d)) (mark m n d) := by
  funext i
  rw [board,FromRay.position,core,clear,clear,mark,distance]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem stock_cell (m : Nat) (d : Device) (i : Int) (hi : 201≤i) :
    template m d i=stock 58 i := by
  rw [template,FromRay.load,FromRay.high _ _ _ _ _ (by omega),prepared,
    Ruler.same (Direction.paired.install true false (!true) true false).2.2 58 _ hi,Rotor.Front.Pair.Compass.DoubleTape.phase,Nat.zero_add]

theorem real_mark (m n : Nat) (d : Device) :
    template m d (endpoint n)=true ∧ board m n d (mark m n d)=false := by
  have a := (loadCount.ready (n+1) true true false).shorten (Nat.lt_succ_self n)
  have c : endpoint n≠endpoint (n+1) := by rw [shape,shape];omega
  constructor
  · rw [template,FromRay.load,FromRay.high _ _ _ _ _ (by rw [shape];omega)]
    have e := a.1
    change clear (prepared true true false) (endpoint (n+1)) (endpoint n)=true at e
    rwa [clear,if_neg c] at e
  rw [background,clear,if_pos rfl]

variable {m n : Nat}

theorem pulse (d : Device) (le : m≤n) (t : Nat) :
    detector.fires (run (board m n d) t) ↔
      t=Receiver.date (tap m) d ∧ d.action (Receiver.result (!decide (m=n)))=0 := by
  rw [board,(good d le).pulse,(ZeroCone.read (live m n d) le).2.1]

theorem changed (d : Device) (le : m≤n) (t : Nat) :
    detector.fires (run (intervention m n d) t) ↔
      test m+t=Receiver.date (tap m) d ∧ d.action (Receiver.result (decide (m=n)))=0 := by
  have a := (good d le).intervene (u:=test m) (p:=200)
    (by unfold tap test;omega) (by unfold tap test;omega) t
  rw [show tap m-test m=8 by unfold tap test;omega] at a
  have b : FromRay.change (core m n d) (test m) 200=ZeroCone.edit (core m n d) m := rfl
  rw [b,(ZeroCone.read (live m n d) le).2.2.1] at a
  exact a

theorem alarm (le : m≤n) (t : Nat) :
    detector.fires (run (board m n Device.skip) t) ↔
      t=Receiver.date (tap m) Device.skip ∧ m=n := by
  rw [pulse _ le]
  exact and_congr Iff.rfl (by by_cases e : m=n <;> simp [e,Device.skip,Receiver.result])

theorem alternative (le : m≤n) (t : Nat) :
    detector.fires (run (intervention m n Device.skip) t) ↔
      test m+t=Receiver.date (tap m) Device.skip ∧ m<n := by
  rw [changed _ le]
  refine and_congr Iff.rfl ?_
  by_cases e : m=n
  · simp [e,Device.skip,Receiver.result]
  simp [e,Device.skip,Receiver.result,show m<n by omega]

end Rule30.Two.Feedback.Five.ZeroPort
