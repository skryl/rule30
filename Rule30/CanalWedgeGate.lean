import Rule30.CanalWedgeTable

namespace Rule30.Coupler.Wedge
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! Four consecutive raw sites. A single quiet word and no
condition on the rest of the concurrent eastern computation. -/
def stock : Nat := 0x8c2adb47
def key (a b c d : Bool) :=
  stock+2^32*a.toNat+2^33*b.toNat+2^34*c.toNat+2^35*d.toNat
def accept (a b c d : Bool) := a || b || c || !d

def Ready (x : Row) (r : Int) := Lower x r 4 ∧ Has x (r+1) 32 stock

def input (x : Row) (r : Int) :=
  accept (x (r+33)) (x (r+34)) (x (r+35)) (x (r+36))

private theorem unit (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j h
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

variable {x : Row} {r : Int}

theorem Ready.full (h : Ready x r) :
    Has x (r+1) 36 (key (x (r+33)) (x (r+34)) (x (r+35)) (x (r+36))) := by
  have g := (((h.2.append (unit x _)).append (unit x _)).append (unit x _)).append (unit x _)
  rw [show r+1+↑(32:Nat)=r+33 by omega,
      show r+1+↑(32+1:Nat)=r+34 by omega,
      show r+1+↑(32+1+1:Nat)=r+35 by omega,
      show r+1+↑(32+1+1+1:Nat)=r+36 by omega] at g
  generalize x (r+33)=a, x (r+34)=b, x (r+35)=c, x (r+36)=d at *
  cases a <;> cases b <;> cases c <;> cases d <;> exact g

private theorem selects : ∀a b c d : Bool,
    let z := key a b c d
    let e := if accept a b c d then high else low
    z/2^30∈e.free ∧ e.val (z/2^30)=z ∧ e.width=36 := by
  decide +kernel

theorem Ready.select (h : Ready x r) :
    (if input x r then high else low).holds x r := by
  let z := key (x (r+33)) (x (r+34)) (x (r+35)) (x (r+36))
  let e := if input x r then high else low
  have g : z/2^30∈e.free ∧ e.val (z/2^30)=z ∧ e.width=36 := selects ..
  refine ⟨z/2^30,g.1,?_⟩
  change Has x (r+1) e.width (e.val _)
  rw [g.2.1,g.2.2]
  exact h.full

theorem Ready.fire (h : Ready x r) (a : input x r=true) :
    trace x r 4 85 ∧ Pulse (run x 85) r := by
  have g := h.select
  rw [if_pos a] at g
  have f := verified h.1 g send
  rw [show highPath.length=85 by decide] at f
  exact ⟨f.1,f.1.2.phase (by decide),f.2⟩

theorem Ready.lock (h : Ready x r) (a : input x r=false) :
    Off x r ∧ Locked (run x 55) r 59 := by
  have g := h.select
  rw [a,if_neg (by decide)] at g
  have f := closed h.1 g sleep
  rw [show lowPath.length=55 by decide] at f
  exact f

end Rule30.Coupler.Wedge
