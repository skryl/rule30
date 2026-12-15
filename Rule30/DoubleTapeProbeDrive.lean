import Rule30.DoubleTapeProbeSupplyClock

/-! A quiet window issues a real instruction every two ticks.
The upper two bits of this four-site register choose signed
addition or a conditional toggle on the two lower bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive
open Ruler
open Supply (Quiet)
set_option Elab.async false

structure Reg where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def view (x : Row) (j : Int) : Reg := ⟨x (j-1),x (j-2),x (j-3),x (j-4)⟩
def Reg.value (v : Reg) := v.c.toNat+2*v.d.toNat
def Reg.tick (v : Reg) (h : Bool) : Reg :=
  ⟨v.a ^^ h, v.b ^^ (v.a || h), v.c ^^ (v.a || v.b), v.d ^^ (v.b || v.c)⟩
def Reg.pulse (v : Reg) (h : Bool) : Reg :=
  ⟨v.a,v.b,v.c ^^ (h && (v.a == v.b)),v.d ^^ ((h || v.a) && (v.b == v.c))⟩
def delta (b : Bool) := if b then 1 else 3

variable {x : Row} {j : Int} {q t n : Nat} {h : Bool}

theorem Reg.correct (v : Reg) (h : Bool) : (v.tick h).tick h=v.pulse h := by
  obtain ⟨a,b,c,d⟩ := v
  revert a b c d h
  decide +kernel

theorem Reg.signed (v : Reg) (e : v.a=v.b) :
    (v.pulse true).value=(v.value+delta v.a)%4 := by
  obtain ⟨a,b,c,d⟩ := v
  revert a b c d
  decide +kernel

theorem first (x : Row) (j : Int) (low : x (j+1)=false) :
    view (frame x 1) j=(view x j).tick (x j) := by
  rw [view,view,Reg.tick,Rotor.tick,Rotor.tick,Rotor.tick,Rotor.tick,
      show j-1+1=j by omega,show j-1+2=j+1 by omega,
      show j-2+1=j-1 by omega,show j-2+2=j by omega,
      show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,
      show j-4+1=j-3 by omega,show j-4+2=j-2 by omega,low,Bool.or_false,
      Bool.or_comm (x (j-2)) (x (j-1)),Bool.or_comm (x (j-3)) (x (j-2))]

theorem one (e : Quiet x j q) (l : t<q) :
    view (frame x (t+1)) j=(view (frame x t) j).tick (x j) := by
  rw [Ruler.add,first _ _ (Bool.or_eq_false_iff.mp (e t l)).1,e.hold _ (by omega)]

theorem two (e : Quiet x j q) (l : t+2≤q) :
    view (frame x (t+2)) j=(view (frame x t) j).pulse (x j) := by
  rw [one e (t:=t+1) (by omega),one e (by omega),Reg.correct]

theorem controls (e : Quiet x j q) (l : 2*n≤q) :
    let u := view (frame x (2*n)) j
    u.a=(view x j).a ∧ u.b=(view x j).b := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ] at l ⊢
    rw [two e l]
    exact ih (by omega)

theorem signed (e : Quiet x j q) (l : 2*n≤q) (hi : x j=true)
    (cmd : (view x j).a=(view x j).b) :
    (view (frame x (2*n)) j).value=((view x j).value+n*delta (view x j).a)%4 := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,Nat.zero_mul,Nat.add_zero]
    exact (show ∀ c d : Bool, c.toNat+2*d.toNat=(c.toNat+2*d.toNat)%4 by decide) _ _
  | succ n ih =>
    rw [Nat.mul_succ] at l
    have b := controls e (n:=n) (by omega)
    have u := b.1.trans (cmd.trans b.2.symm)
    rw [Nat.mul_succ,two e l,hi,Reg.signed _ u,ih (by omega),b.1,Nat.succ_mul,
      ←Nat.add_assoc,Nat.mod_add_mod]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive
