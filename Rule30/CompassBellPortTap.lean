import Rule30.CompassBellPortBoard
import Rule30.TransitFrontRegister

/-!
Read the growing dyadic clock under the record. All calibration is
a bounded function of the message and the desired precision. The
new leading one gives an explicit bound on each tap search.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Ruler (frame)
open Transit.Front (Rays sample find)
open Pulse (Word)

def bound (d : Word) (k : Nat) := margin d+2*(416*2^k)

def diff (d : Word) (k n : Nat) :=
  frame (master d) (416*2^k) (-↑n) ^^ master d (-↑n)

def tap (d : Word) (k : Nat) : Int := -↑(Odometer.first (diff d k) (bound d k))

variable (d : Word)

theorem alive (k : Nat) : diff d k (bound d k)=true := by
  have a : 0<416*2^k := Nat.mul_pos (by decide) (Nat.two_pow_pos k)
  rw [diff,frame,(edge d).2 _ (by unfold bound; omega),
    show -(↑(bound d k):Int)+↑(416*2^k:Nat)= -↑(margin d)-↑(416*2^k:Nat) by
      unfold bound; omega,
    ((edge d).after _).1]
  rfl

theorem carry : Rays (master d) 416 (tap d) := by
  intro k
  obtain ⟨_,w,h⟩ := Odometer.first_spec (diff d k) (bound d k)
  constructor
  · intro e
    have z : diff d k (Odometer.first (diff d k) (bound d k))=false := by
      unfold tap at e
      rw [diff,e,Bool.xor_self]
    rw [h z,alive] at z
    contradiction
  intro i hi
  by_cases a : i≤0
  · unfold tap at hi
    have z : diff d k (-i).toNat=false := w _ (by omega)
    rw [diff,show -(↑(-i).toNat:Int)=i by omega] at z
    exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ z
  rw [screenAt d _ i (by omega),Bridge.reset.multiple _ _ (by omega),upper _ _ (by omega)]

def offset (x : Row) := (416-wait x)%416

theorem timestamp (t : Nat) : offset (frame (master d) t)=t%416 := by
  have h := aligned d t
  have lo : wait (frame (master d) t)≤415 := (Odometer.first_spec ..).1
  rw [offset]
  omega

def passes (x : Row) (k : Nat) :=
  find (master d) 416 (tap d) 0 (offset x) (fun i => x (tap d i)) k

theorem passes_value (t k : Nat) :
    passes d (frame (master d) t) k=t/416%2^k := by
  rw [passes,timestamp]
  apply (carry d).unique (Nat.mod_lt _ (Nat.two_pow_pos k))
  intro i hi
  have g := (carry d).periodic 0 (t%416) (t/416%2^k) k (t/416/2^k) i hi
  rw [Nat.mod_add_div] at g
  rw [←g,sample,Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.mod_add_div]

def now (x : Row) (k : Nat) := offset x+416*passes d x k

theorem now_value (t k : Nat) : now d (frame (master d) t) k=t%(416*2^k) := by
  rw [now,timestamp,passes_value]
  have lo := Nat.mod_lt (t/416) (Nat.two_pow_pos k)
  let a := t%416+416*(t/416%2^k)
  have b : a<416*2^k := by unfold a; omega
  have split : t=a+416*2^k*(t/416/2^k) := by
    unfold a
    rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div,Nat.mod_add_div]
  exact (show a=t%(416*2^k) by
    conv => rhs; lhs; rw [split]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b])

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
