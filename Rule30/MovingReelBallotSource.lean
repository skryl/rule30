import Rule30.MovingReelBallotRank

/-!
One original packed register suffices for a physical selection. The
chosen incoming bit is an ordinary command of the compiled program.
-/
namespace Rule30.MovingReel.Ballot
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin.Track
open Coupler.Beacon (Pass cell slot commandAt bit Fires fired)

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u v : Word} {h : Nat}

def launch (u : Word) := startAt u (cell a)

theorem rankOf (h : Nat) (u : Word) (m : u.length%2^(h+2)=2^h) :
    u.length%2^(h+1)=2^h := by
  have q : 2^(h+1)∣2^(h+2) := by rw [Nat.pow_succ 2 (h+1)];exact Nat.dvd_mul_right _ _
  rw [←Nat.mod_mod_of_dvd u.length q,m,Nat.mod_eq_of_lt]
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos h
  omega

structure Contact (w : List α) (u : Word) (h : Nat) (v : Word) : Prop where
  pass : Pass a c w u h v
  incoming : u[address (cell a) h]?=some (bit c w)
  physical : run (launch a u) (143*h+132) 3=bit c w
  ordinary : Fires (a.program c) u (commandAt a (a.program c) u (h+1))
    (run (launch a u) (143*h+132) 3)
  alarm : Gauge.heard (launch a u) (143*h+163) (kind c w=.halt)

theorem contact (p : Pass a c w u h v) : Contact a c w u h v := by
  have d := received (rankOf _ _ p.height) p.register p.reads
  refine ⟨p,d.1,d.2.1,?_,?_⟩
  · rw [launch,d.2.1]
    exact fired a p.register p.reads
  have m : (kind c w=.halt)=(bit c w=false) := by simp [bit]
  rw [m]
  exact d.2.2

theorem activation (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : Ready c w) (r : a.Represents c w u) : ∃h v,Contact a c w u h v := by
  obtain ⟨h,v,p⟩ := Coupler.Beacon.command a c ne hw r
  exact ⟨_,_,contact a c p⟩

theorem reports (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : Ready c w) (r : a.Represents c w u) :
    detector.eventually (launch a u) ↔ kind c w=.halt := by
  obtain ⟨h,v,p⟩ := activation a c ne hw r
  exact p.alarm.correct

end Rule30.MovingReel.Ballot
