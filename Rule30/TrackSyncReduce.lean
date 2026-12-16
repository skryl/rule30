import Rule30.TrackSingletonResult
import Rule30.TrackSignalAnchor

/-! A length-indexed family of the actual Track table.
Only two literal input slots are constrained. The central one
chooses a halting or an infinite continuation. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

def payload : Word := [false,false,true,false,false]
def table := Shape.table payload
def size (h : Nat) := 2^h*5
def lead (h : Nat) := 40*size h-100
def index (h : Nat) := lead h+80
def trimmed (b : Bool) := [false,b,false]

def Good (h : Nat) (w : Word) (b : Bool) :=
  w.length=size h ∧ pick (2^(h+1)) 0 w=trimmed b

theorem count (h : Nat) : 5≤size h ∧ index h+20=40*size h := by
  have := Nat.two_pow_pos h
  unfold index lead size
  omega

variable {h : Nat} {w : Word} {b : Bool}

theorem Good.chosen (g : Good h w b) : w[2^h*2]?=some b := by
  have t := pick_at_of_pos (Nat.two_pow_pos (h+1)) 0 w 1
  rw [g.2,Nat.add_zero,Nat.mul_one,Nat.pow_succ] at t
  exact t.symm

theorem Good.stops (g : Good h w b) :
    Weave.Stops (machine payload).compile (false,w) ↔ b=false :=
  TrackSignal.selected (P:=payload) (s:=0) ⟨rfl,rfl⟩ w h b g.1 g.chosen

theorem Good.next (g : Good (h+1) w b) : Good h (thin w) b := by
  constructor
  · rw [thin_length,g.1,size,size,Nat.pow_succ];omega
  have u := g.2
  rw [Nat.pow_succ 2 (h+1),Nat.mul_comm (2^(h+1)) 2,
    Timing.double_pick w _ (Nat.two_pow_pos _)] at u
  exact u

theorem swept (w : Word) :
    iterateSource CTS.next (boundary payload w) (20*w.length)=
    Weave.start (machine payload).compile (decide (w.length%2=1),thin w) := by
  have f : Weave.cost (machine payload).compile (false,w)=20*w.length := by
    rw [Timing.sweep_cost _ _ _ (by decide)];simp
  rw [boundary,←f,Weave.step,Weave.Machine.exactly,halve]

theorem Good.reduced (g : Good h w b) :
    iterateSource CTS.next (boundary payload w) (lead h)=
      Weave.start (machine payload).compile (true,trimmed b) := by
  induction h generalizing w with
  | zero =>
    have z : w.length=5 := g.1
    rw [show lead 0=20*w.length by rw [z];rfl,swept,z,←Timing.thin_pick]
    rw [show pick 2 0 w=trimmed b from g.2];rfl
  | succ h ih =>
    have u : w.length=2*size h := by rw [g.1,size,size,Nat.pow_succ];omega
    have v := (count h).1
    have e : lead (h+1)=20*w.length+lead h := by
      have z := g.1
      unfold lead
      omega
    rw [e,Code.plus,swept,u,show decide (2*size h%2=1)=false by simp]
    exact ih g.next

end Rule30.TrackSync
