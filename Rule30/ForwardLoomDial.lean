import Rule30.ForwardLoomLensReference

/-! Calibrate one strobe rate against many off-schedule samples.
A single actuator, the rate, preserves all Glass outputs. It can
set a requested bit independently at each of many reference
dates with distinct dyadic orders. -/
namespace Rule30.ForwardLoom.Dial
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Lens (factor)

structure Trial where
  order : Nat
  date : Nat
  value : Bool

def Trial.valid (a : Trial) (J : Nat) :=
  a.order+4≤J ∧ ∃u,a.date=2^a.order*u ∧ u%2=1

def earlier (a b : Trial) := a.order<b.order

def clear (xs : List Trial) (J : Nat) :=
  (∀a∈xs,a.valid J) ∧ xs.Pairwise earlier

variable (c : Clock) (J : Nat)

def read (m : Nat) (a : Trial) := c.row (factor m*a.date) (c.tap J)
def put (a : Trial) (m : Nat) :=
  if read c J m a=a.value then m else m+2^(J-a.order-4)
def compile (xs : List Trial) := xs.foldr (put c J) 0

private theorem shift (k m : Nat) (a : Trial) :
    factor (m+2^k)*a.date=factor m*a.date+2^(k+4)*a.date := by
  rw [factor,factor,Nat.mul_add,←Nat.add_assoc,Nat.add_mul,Nat.pow_add,Nat.mul_comm 16 (2^k)]

theorem toggled {a : Trial} (h : a.valid J) (m : Nat) :
    read c J (m+2^(J-a.order-4)) a=(!read c J m a) := by
  obtain ⟨g,u,e,o⟩ := h
  have p : 2^(J-a.order-4+4)*a.date=2^J*u := by
    rw [e,←Nat.mul_assoc,←Nat.pow_add,show J-a.order-4+4+a.order=J by omega]
  rw [read,read,shift,p,c.stride,o]
  simp

theorem stable {a b : Trial} (h : earlier a b) (g : b.valid J) (m : Nat) :
    read c J (put c J a m) b=read c J m b := by
  rw [put]
  split
  · rfl
  obtain ⟨u,v,e,_⟩ := g
  have z : J<J-a.order-4+4+b.order := by unfold earlier at h;omega
  rw [read,read,shift]
  have p : 2^(J-a.order-4+4)*b.date=2^(J-a.order-4+4+b.order)*v := by
    rw [e,←Nat.mul_assoc,←Nat.pow_add]
  rw [p,c.periodic _ _ _ _ (c.decreasing z)]

theorem fitted {a : Trial} (h : a.valid J) (m : Nat) :
    read c J (put c J a m) a=a.value := by
  rw [put]
  split
  · assumption
  rename_i d
  rw [toggled c J h,Bool.eq_not_of_ne d,Bool.not_not]

theorem sound {xs : List Trial} (h : clear xs J) :
    ∀a∈xs,read c J (compile c J xs) a=a.value := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨g,p⟩ := h
    obtain ⟨b,t⟩ := List.pairwise_cons.mp p
    intro a ha
    rw [compile,List.foldr_cons,←compile]
    rcases List.mem_cons.mp ha with e|l
    · subst a;exact fitted c J (g x (by simp)) _
    rw [stable c J (b _ l) (g a ha)]
    exact ih ⟨fun y w => g _ (List.mem_cons_of_mem _ w),t⟩ a l

end Rule30.ForwardLoom.Dial
