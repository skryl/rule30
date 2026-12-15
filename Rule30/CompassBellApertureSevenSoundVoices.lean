import Rule30.CompassBellApertureSevenSoundBracket
import Rule30.ForwardLoomSparkRate

/-! A single strobe multiplier can handle different moving tap
indices and different dyadic orders at once. The parameter that
must be distinct is the difference between the index and order. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Voices
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open ForwardLoom.Dial (Trial)
open ForwardLoom.Lens (factor)

structure Note where
  site : Nat
  test : Trial

def bit (a : Note) := a.site-a.test.order-4
def before (a b : Note) := bit b<bit a
def Valid (a : Note) := a.test.valid a.site
def Ready (xs : List Note) := (∀a∈xs,Valid a) ∧ xs.Pairwise before

variable (c : Clock)
def dial (xs : List Note) := xs.foldr (fun a m => ForwardLoom.Dial.put c a.site a.test m) 0

theorem stable {a b : Note} (h : before a b) (u : Valid b) (m : Nat) :
    ForwardLoom.Dial.read c b.site (ForwardLoom.Dial.put c a.site a.test m) b.test=ForwardLoom.Dial.read c b.site m b.test := by
  rw [ForwardLoom.Dial.put]
  split
  · rfl
  obtain ⟨g,v,e,_⟩ := u
  have l : b.site<a.site-a.test.order-4+4+b.test.order := by unfold before bit at h;omega
  have y : factor (m+2^bit a)*b.test.date=factor m*b.test.date+
      2^(bit a+4+b.test.order)*v := by
    rw [factor,factor,Nat.mul_add,←Nat.add_assoc,Nat.add_mul,Nat.pow_add,
      Nat.pow_add 2 _ 4,Nat.mul_comm 16 (2^bit a),show 2^4=16 from rfl,Nat.mul_assoc _ (2^b.test.order),←e]
  rw [ForwardLoom.Dial.read,ForwardLoom.Dial.read,show a.site-a.test.order-4=bit a from rfl,y]
  change b.site<bit a+4+b.test.order at l
  rw [c.periodic _ _ _ _ (c.decreasing l)]

theorem sound {xs : List Note} (h : Ready xs) :
    ∀a∈xs,ForwardLoom.Dial.read c a.site (dial c xs) a.test=a.test.value := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨g,p⟩ := h
    obtain ⟨b,t⟩ := List.pairwise_cons.mp p
    intro a ha
    rw [dial,List.foldr_cons,←dial]
    rcases List.mem_cons.mp ha with e|l
    · subst a;exact ForwardLoom.Dial.fitted c _ (g x (by simp)) _
    rw [stable c (b _ l) (g a ha)]
    exact ih ⟨fun y w => g _ (List.mem_cons_of_mem _ w),t⟩ a l

end Rule30.Watched.Control.Seven.Edge.Sound.Voices
