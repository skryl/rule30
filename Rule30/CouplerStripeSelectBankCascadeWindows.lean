import Rule30.CouplerStripeSelectBankCascadeStep
import Rule30.CouplerStripeSelectBankCascadePulses

/-! All four tests have one physical launch, flight and
following first emission per trigger. Both launch dates translate
by the very same offset. The receiver can take each old value
independently of the sender's emitted bit. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge.Bank.Rail (tracking)

attribute [local irreducible] Carrier.ray first leave index

structure Window (x : Row) (s t n k : Nat) (f : Nat → Bool) (q r : Bool) : Prop where
  offset : k<4
  pulse : Start x s (t+interval n*k)
  firstPath : Link x s (t+interval n*k) n
  secondPath : Link x s (t+interval n*k+4) n
  west : tracking x (wake x s n) (index x s n) (interval n*k) (command x s t n ^^ q)
  lower : ∀i,i<n → issued x s (t+interval n*k) i=issued x s t i
  firstTime : leave x s (t+interval n*k) n=leave x s t n+interval n*k
  secondTime : leave x s (t+interval n*k+4) n=leave x s (t+4) n+interval n*k
  arrives : arrive x s (t+interval n*k) n=arrive x s t n+interval n*k
  length : duration x s (t+interval n*k) n=duration x s t n
  result : Hit x s (t+interval n*k) n f (sign x s t n f) q r

def Four (x : Row) (s t n : Nat) (f : Nat → Bool) :=
  ∀q r : Bool, ∃k,Window x s t n k f q r

variable {x : Row} {s t n : Nat} {f : Nat → Bool}

theorem four (h : Loaded x s) (d : Flips x s (n+1) f) (a : Start x s t)
    (l : settledAt x s (n+1)≤t) (e : delta f t≠delta f (t+interval n)) :
    Four x s t n f := by
  intro q r
  obtain ⟨k,b,c⟩ := trials h d l e q r
  have p := phase h a
  have y := a.late
  have m := enough h l (Nat.le_succ n)
  refine ⟨k,b,root h (by omega) (phaseMany _ _ p),linked h (by omega),linked h (by omega),
    sameWest h m k c.1,fun _ g => lowerMany h m k g,departMany h m k,?_,
    arriveMany h m k,durations h m k,c⟩
  rw [show t+interval n*k+4=t+4+interval n*k by omega,departMany h (by omega)]

theorem throughout (h : Loaded x s) (d : Flips x s (n+1) f) (a : Start x s t)
    (l : settledAt x s (n+1)≤t) :
    ∃u,t≤u ∧ u<t+interval n ∧ Start x s u ∧ Four x s u n f ∧
      delta f u≠delta f (u+interval n) := by
  obtain ⟨u,b,c,p,e⟩ := differs d l (phase h a)
  have z := root h (Nat.le_trans a.late b) p
  exact ⟨u,b,c,z,four h d z (Nat.le_trans l b) e,e⟩

end Rule30.WriteChain.Select.Bank.Cascade
