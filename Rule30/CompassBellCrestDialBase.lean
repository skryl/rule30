import Rule30.CompassBellCrestScope
import Rule30.CompassBellApertureXor

/-!
A stream of arbitrary binary comparisons, each taking 400 ordinary
ticks. After exhaustion, silent checkpoints may continue indefinitely.
A locked initial one distinguishes the initial comparison from every
later live checkpoint.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Watched (Locked alarm)
open Watched.Control (input probe Gap First launch Stable)
open Watched.Control.Store (Held)
open Aperture.Digits.Xor (gate program meet)

abbrev Stream := List (Bool × Bool)

def bundle (z : Bool × Bool) : Aperture.Digits.Xor.Pair := ⟨z.1,z.2,4⟩
def plan (u : Stream) := program (u.map bundle)
def test (u : Stream) (i : Nat) := u[i]?.getD (false,false)
def Equal (u : Stream) (i : Nat) := (test u i).1=(test u i).2
def Live (u : Stream) (d : Nat) := ∀ i<d, Equal u i
def Fault (u : Stream) (d : Nat) := Live u d ∧ ¬Equal u d

variable {u : Stream} {z : Bool × Bool} {d w : Nat}

theorem Live.prior (h : Live u (d+1)) : Live u d := fun i l => h i (by omega)

theorem peel (z : Bool × Bool) (u : Stream) (d : Nat) :
    Live (z::u) (d+1) ↔ z.1=z.2 ∧ Live u d := by
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun i l => h (i+1) (by omega)⟩
  rintro ⟨a,b⟩ (_|i) l
  · exact a
  exact b i (by omega)

theorem cycle {x : Nat} (h : Stable x) (n : Nat) :
    ∃ y, Stable y ∧ Gap (launch [] x) (10*n) (launch [] y) := by
  induction n generalizing x with
  | zero => exact ⟨x,h,Gap.refl _⟩
  | succ n ih =>
    have g := Watched.Control.cycle h
    obtain ⟨y,b,a⟩ := ih g.2
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨y,b,g.1.trans a⟩

theorem low {x : Nat} (h : Stable x) : launch [] x 2=false := by
  have t : ∀ y∈Watched.Control.A,y.testBit 1=false := by decide
  rw [launch,show (2:Int)=1+↑(1:Nat) by decide,Watched.Control.right]
  exact (Watched.initial x 13 1 (by decide)).trans (t _ h)

theorem finish (h : Held w false) :
    ∃ x, Stable x ∧ Gap (input probe w) 60 (launch [] x) := by
  let a := w <<< 1
  have b : a.testBit 0=false := by simp [a,Nat.testBit_shiftLeft]
  have z : (Watched.tick false a).testBit 0=false := by
    rw [Watched.tick_zero]
    simp [a,Nat.testBit_shiftLeft,h.value,localRule]
  have p := Watched.Control.jump probe a b
  have q := Watched.Control.jump [54,3] (Watched.tick false a) z
  have v := Watched.Control.safe_exit (Watched.tick false (Watched.tick false a))
  exact ⟨_,v.2,(p.trans q).trans v.1⟩

theorem tail (h : Held w false) (d : Nat) :
    (run (input probe w) (400*d)) 2=false ∧
      ∀ t<400*d,¬ alarm.fires (run (input probe w) t) := by
  cases d with
  | zero =>
    have g := Watched.Control.operand probe w 0
    exact ⟨g.trans h.value,by intro t l;omega⟩
  | succ d =>
    obtain ⟨_,b,g⟩ := finish h
    obtain ⟨_,r,e⟩ := cycle b (34+40*d)
    have f := g.trans e
    rw [show 400*(d+1)=60+10*(34+40*d) by omega]
    exact ⟨by rw [f.eq];exact low r,f.silent⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
