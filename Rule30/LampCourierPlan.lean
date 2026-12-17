import Rule30.LampHopResult

/-!
The three outward flights have lengths 20, 326 and 4512. In addition to
the two actual runs, check the entire tree obtained by independently
choosing the bit at each remote site. Times below are ordinary ticks.
-/
namespace Rule30.Quick.LampCourier
open LampHop (go stored bit safe)
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000

/-- Only site four varies in the initial word. -/
def seed (a : Bool) : Nat := if a then 31 else 23

def firstBase (a : Bool) := go (seed a) 2          -- 16
def firstNext (a b : Bool) := stored (firstBase a) 5 24 b -- 24
def secondLaunch (a b : Bool) := go (firstNext a b) 23 -- 208
def secondBase (a b : Bool) := go (firstNext a b) 63 -- 528
def secondNext (a b c : Bool) := stored (secondBase a b) 7 330 c -- 536
def instruction (a b c : Bool) := go (secondNext a b c) 332 -- 3192
def thirdBase (a b c : Bool) := go (secondNext a b c) 897 -- 7712
def thirdNext (a b c d : Bool) := stored (thirdBase a b c) 0 4513 d -- 7720
def finalBase (a b c d : Bool) := go (thirdNext a b c d) 3989 -- 39632
def finalBit (a b c d : Bool) := bit (finalBase a b c d) 6 0 -- 39638

def Low (a b c : Bool) : Prop :=
  Ready (seed a) ∧ LampHop.accepts (seed a) 1 ∧ bit (seed a) 1 4=(!a) ∧
  bit (firstBase a) 4 24=true ∧ bit (firstBase a) 5 24=(!a) ∧
  safe (firstBase a) 5 24 b ∧ Ready (firstNext a b) ∧
  LampHop.accepts (secondLaunch a b) 1 ∧ bit (secondLaunch a b) 1 4=(!b) ∧
  bit (secondBase a b) 7 330=(!b) ∧ safe (secondBase a b) 7 330 c ∧
  Ready (secondNext a b c) ∧ Pace.Active (instruction a b c) ∧
  mark (instruction a b c)=(!c) ∧ bit (thirdBase a b c) 0 4513=(!c)

instance (a b c : Bool) : Decidable (Low a b c) := by unfold Low;infer_instance

theorem low : ∀ a b c, Low a b c := by decide +kernel

theorem safeThird : ∀ a b c d, safe (thirdBase a b c) 0 4513 d ∧
    Ready (thirdNext a b c d) := by decide +kernel

theorem previous : ∀ a, bit (secondBase a (!a)) 6 330=(!a) ∧
    bit (go (secondNext a (!a) a) 896) 7 4513=a := by decide +kernel

end Rule30.Quick.LampCourier
