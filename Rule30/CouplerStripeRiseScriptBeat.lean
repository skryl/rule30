import Rule30.CouplerStripeRiseScriptTiming

/-! Use a fixed nineteen-beat spacing. The number of probes
and the number of states for timing and comparison are independent
of the length of the input. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def choice (b : Bool) : Ordering := if b then .gt else .lt

def Seen (x : Row) (m s : Nat) (o : Ordering) :=
  ∃k a,Mark x s k a ∧ tick s+3*k<tick (skip m s) ∧
    read x (tick (skip m s)) k a=o

def Turn (x : Row) (m s : Nat) (b : Bool) := Seen x m s (choice b)

variable {x : Row} {m s t : Nat} {i j : Int} {a b : Bool} {o f : Ordering}

theorem beat (m s : Nat) : Apart m s (skip m s) := ⟨9,rfl⟩

theorem grows (m s : Nat) (b : Bool) : s<jump m s b := by
  have : 0<2^m := Nat.pow_pos (by decide)
  cases b <;> simp [jump] <;> omega

theorem timetable (m s : Nat) (b : Bool) :
    jump m s b=resume m (skip m s) b 9 := by
  cases b <;> simp [jump,resume,skip,shift,beats] <;> omega

theorem safe (m s : Nat) (b : Bool) :
    tick (skip m (skip m s))+weight m+width (m+1)≤tick (jump m s b) := by
  rw [timetable,elapsed]
  have : 0<2^m := Nat.pow_pos (by decide)
  cases b <;> simp [tick,skip,shift,beats] <;> omega

theorem Seen.unique (u : Seen x m s o) (v : Seen x m s f) : o=f := by
  obtain ⟨k,a,y,_,rfl⟩ := u
  obtain ⟨l,b,z,_,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := Track.unique y z
  rfl

theorem Turn.unique (u : Turn x m s a) (v : Turn x m s b) : a=b := by
  have := Seen.unique u v
  cases a <;> cases b <;> first | rfl | contradiction

theorem see (p : Pivot.Enabled x) (l : 0<s) (d : Small m i)
    (v : Visit x (tick s) i) (u : Visit x (tick (skip m s)) j) :
    (i<j → Turn x m s true) ∧ (j<i → Turn x m s false) ∧ (i=j → Seen x m s .eq) := by
  obtain ⟨k,a,w,y,rfl⟩ := v
  have z : Mark x s k a := Track.ride y.scan (by decide) (by omega)
  have g := quick d s
  rw [time] at g
  have c := correct p (k:=k) (by have := (beat m s).later;omega) (by omega) u a
  exact ⟨fun h => ⟨k,a,z,g,c.2.2.mpr h⟩,fun h => ⟨k,a,z,g,c.1.mpr h⟩,
    fun h => ⟨k,a,z,g,c.2.1.mpr h.symm⟩⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
