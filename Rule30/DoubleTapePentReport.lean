import Rule30.DoubleTapeSealEnd
import Rule30.DoubleTapePentPatch

/-! A fixed delimiter after the last arbitrary five-state payload. Take
one last map to project the output to the two trit phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Report
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

abbrev alarm := Seal.alarm

def code := 52639102469951572895517325543235505478367847002626078656587103547548599736911841648550

def keys := exitCodes.take 15

theorem safe : keys.all Dense.safe=true := by decide +kernel

theorem checked : Seal.check keys code=true ∧ Seal.Valid code := by decide +kernel

def result (q : State) : State := if q=0 then 0 else 1
def closing := table result
def load (p : Stream) (i : Nat) : Nat → Row
  | 0 => closing.make Seal.stop
  | k+1 => (p i).make (load p (i+1) k)

def lower (p : Stream) (n i : Nat) := load p i (n-i)
def word (p : Stream) (n : Nat) (q : State) : Row := fun j =>
  if j< -2 then lower p n 0 (j+2) else Pent.select (seed 4) q j
def time (p : Stream) (n : Nat) := Stream.clock p n+6566
def fits (p : Stream) (n : Nat) := ∀ i<n, (p i).period≤9292

variable {x y : Row} {v : Loop} {p : Stream} {i n t : Nat} {q : State}

theorem opener (d : Down x (v.make y)) : Fits x (-287) 285 code := by
  have a : Three.Down x (Dense.load keys
      (Dense.load (exitCodes.drop 15) (Dense.load v.device.tape (supply v.drift y)))) := d
  exact Seal.fixed a safe checked.1 rfl

theorem no_open (h : alarm.fires x) (f : Down (run x t) (v.make y)) (le : t≤9292) :
    False := Seal.away h (opener f) checked.2 le

theorem down (p : Stream) (n : Nat) (q : State) : Down (word p n q) (lower p n 0) := by
  intro j hi
  rw [shift,word,if_pos (by omega),show j+ -2+2=j by omega]

theorem lower_next (lt : i<n) : lower p n i=(p i).make (lower p n (i+1)) := by
  rw [lower,lower,show n-i=n-(i+1)+1 by omega,load]

theorem here (p : Stream) (n : Nat) (q : State) : Mode (word p n q) q :=
  ((seed_ready 4).select q).copy fun _ _ => if_neg (by omega)

def bit (q : State) : Three.State := if q=0 then 0 else 1

theorem project (h : Mode x (result q)) : Three.Mode x (bit q) := by
  unfold result at h
  unfold bit
  split at h
  · rename_i e
    rw [if_pos e]
    exact h.zero
  rename_i e
  rw [if_neg e]
  exact h.one

theorem finish (h : Down x (lower p n n)) (b : Mode x q) :
    Three.Down (run x 6566) Seal.stop ∧ Three.Mode (run x 6566) (bit q) := by
  rw [lower,Nat.sub_self,load] at h
  have a := transfer (f:=result) h b
  exact ⟨a.1,project a.2⟩

theorem final (h : Down x (lower p n n)) (b : Mode x q) (t : Nat) :
    alarm.fires (run x t) ↔ t=6566 ∧ q=0 := by
  obtain ⟨a,e⟩ := finish h b
  rw [alarm,Seal.start a e (by decide)]
  simp [bit]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Report
