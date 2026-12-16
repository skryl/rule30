import Rule30.DoubleRelayBobbinTrackLocatorAuthenticate

/-! On any compiled latch marker the entire initial word has been read. The last necessary sample at the stationary listener precedes the report by a factor exceeding one million. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

namespace Probe

def east (p : CTS.Program) := (Queue.data p).length+1

theorem east_le (p : CTS.Program) : east p≤(Queue.panel p).P := by
  change (Queue.data p).length+1≤HeadBoundary.power ((Queue.data p).length+2)*2^4
  have := HeadBoundary.capacity ((Queue.data p).length+2)
  omega

variable {p : CTS.Program} {g n t : Nat} {w v : Word}

theorem early (a : Origin.Appears p w Origin.singleton n t)
    (l : w.length≤n) (h : g≤(Queue.panel p).P) :
    1000000*due p g w 2<t := by
  have d := Origin.date_iff.mp a
  have z := (Queue.Diagonal.budget p (Queue.limit 0 w+2)).2
  have e := Nat.mul_le_mul_left (Queue.panel p).P (Queue.range 0 w).2
  have b : 2^(Queue.limit 0 w)≤8^n := by
    rw [Queue.limit,Nat.zero_add,Nat.pow_mul,show (2:Nat)^3=8 by decide]
    exact Nat.pow_le_pow_right (by decide) l
  have m := Nat.mul_le_mul_left (Queue.panel p).P b
  have c : 1≤2^(Queue.limit 0 w) := Nat.two_pow_pos _
  have u := Nat.mul_le_mul_left (Queue.panel p).P c
  have y : 0<(Queue.panel p).P := (Queue.panel p).e.positive _
  rw [Nat.mul_one] at u
  rw [Nat.pow_add,←Nat.mul_assoc (Queue.panel p).P,show (2:Nat)^2=4 by decide] at z
  rw [Queue.stamp,Origin.age,show Queue.body Origin.singleton+1=9586983 by decide,
    ←Nat.mul_assoc] at d
  unfold due
  omega

private theorem crossed (m : Weave.Machine) (v : Word) (i : Nat) :
    (Weave.input v).length≤Weave.clock m.compile (false,v) (i+1) := by
  rw [Weave.length]
  induction i with
  | zero =>
    rw [Weave.clock,Weave.clock,Weave.state,Weave.cost,Nat.zero_add]
    exact Nat.le_add_right ..
  | succ i ih =>
    rw [Weave.clock]
    omega

theorem consumed {P : Word} (l : 1<v.length)
    (e : Latch.Sensor.event P v n t) :
    (Weave.input v).length≤n := by
  obtain ⟨i,d,b⟩ := (Contact.sensorDate (Latch.machine P) v n).mp ⟨t,e⟩
  cases i with
  | zero =>
    have f : v=[false] := congrArg Prod.snd b
    rw [f] at l
    contradiction
  | succ i =>
    rw [d]
    exact crossed _ _ _

theorem long {α : Type} (a : Alphabet α) (c : Controller α) (v : List α) :
    1<(Latch.input a c v).length := by
  rw [Latch.input_length]
  have := (Latch.enlarge a).base
  omega

end Probe

end Rule30.DoubleRelay.Bobbin.Track.Locator
