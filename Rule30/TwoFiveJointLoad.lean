import Rule30.TwoFiveFromRayEdit
import Rule30.DoubleTapeSocketAdd

/-!
A geometric countdown and an arbitrary-precision, base-four
counter with a real borrow chain. Prepare a five-state consumer
below the chain, independently of the geometric input.
-/
namespace Rule30.Two.Feedback.Five.Joint
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Cascade (Digit mirrored)
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler (frame)

def start (k m : Nat) := Transfer.period k*m
def relay (k m : Nat) := start k m+5930
def time (k m : Nat) := relay k m+8*k
def mark (k n : Nat) := Transfer.marker (Transfer.scale k*n)
def base (k a : Nat) := mirrored a (k+1)
def low (k a : Nat) := Transfer.first (base k a)
def digits (k a : Nat) := Transfer.rest (base k a) k

theorem length (k a : Nat) : (digits k a).length=k := Transfer.rest.length _ _

def template (k a m : Nat) (d : Device) :=
  FromRay.load (Transfer.template (low k a) (digits k a)) (Transfer.floorRay k) (time k m) d

def core (k a m n : Nat) (d : Device) := clear (template k a m d) (mark k n)

def Live (x : Row) (k a n : Nat) :=
  Transfer.Active x (low k a) (digits k a) n

theorem scaled (k n : Nat) : n≤Transfer.scale k*n := Nat.le_mul_of_pos_left _ (Transfer.scale.pos _)

theorem shape (k n : Nat) : mark k n=5521+116352*↑(Transfer.scale k*n) := by
  unfold mark Transfer.marker rightCell Direction.count
  omega

theorem upper (k a m : Nat) (d : Device) (i : Int) (hi : Transfer.floorRay k≤i) :
    template k a m d i=Transfer.template (low k a) (digits k a) i :=
  FromRay.high _ _ _ _ _ hi

theorem live (k a m n : Nat) (d : Device) : Live (core k a m n d) k a n := by
  constructor
  · rw [length]
    apply Transfer.mark
    intro i hi
    rw [upper _ _ _ _ _ (by unfold Transfer.floorRay;omega),Transfer.template.top _ _ _ hi]
  intro i lo hi
  rw [length] at lo
  rw [core,clear,if_neg (by rw [shape];omega),upper _ _ _ _ _ lo]

variable {x y : Row} {k a n b m : Nat}

theorem safe (f : Live x k a n) (g : Live y k a b) (le : m≤n) (lt : m≤b)
    (same : ∀ i<201, x i=y i) (i : Int) (hi : i<Transfer.floorRay k) :
    frame x (time k m) i=frame y (time k m) i := by
  have e : ∀ j<201, frame x (start k m) j=frame y (start k m) j := by
    have h := f.1
    have j := g.1
    rw [length] at h j
    have bound (u : Nat) (hu : m≤u) : start k m<129280*(Transfer.scale k*u)+5910 := by
      have l := Nat.mul_le_mul_left (Transfer.scale k) hu
      unfold start Transfer.period
      rw [Nat.mul_assoc]
      omega
    intro z hz
    rcases Nat.le_total b n with q|q
    · exact Transfer.common h j (Nat.mul_le_mul_left _ q) same _ (bound b lt) z hz
    exact (Transfer.common j h (Nat.mul_le_mul_left _ q) (fun _ hi => (same _ hi).symm)
      _ (bound n le) z hz).symm
  have h := (Transfer.Active.restore f le).1
  have j := (Transfer.Active.restore g lt).1
  rw [length] at h j
  have low := Transfer.body h j e
  rw [time,relay,Ruler.add x _ (8*k),Ruler.add y _ (8*k),Ruler.add x,Ruler.add y]
  apply light_cone
  intro z _ hz
  exact low z (by unfold Transfer.floorRay at hi;omega)

/-- The controller calculation only sees the unmarked upper template.
    A distant endpoint serves as a proof of agreement. -/
theorem good (k a m n : Nat) (d : Device) (le : m≤n) :
    FromRay.Good (core k a m n d) (Transfer.floorRay k) (time k m) d := by
  let b := m+2*time k m+1
  have ext : FromRay.Good (core k a m b d) (Transfer.floorRay k) (time k m) d := by
    apply (FromRay.default_good (Transfer.template (low k a) (digits k a))
      (Transfer.floorRay k) (time k m) d).other
    intro i hi
    apply light_cone
    intro j _ top
    have e : 2*time k m≤Transfer.scale k*b := Nat.le_trans (by unfold b;omega) (scaled k b)
    exact if_neg (by rw [shape];unfold Transfer.floorRay at hi;omega : j≠mark k b)
  apply ext.other
  apply safe (live k a m n d) (live k a m b d) le (by unfold b;omega)
  intro i hi
  rw [core,core,clear,clear,if_neg (by rw [shape];omega),if_neg (by rw [shape];omega)]

end Rule30.Two.Feedback.Five.Joint
