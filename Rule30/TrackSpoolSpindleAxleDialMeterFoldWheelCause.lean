import Rule30.TrackSpoolSpindleAxleDialMeterFoldWheelRun

/-!
The timing-only "wire" has 64 full epochs per signed unit, plus
one short extra delay for true. After normalization the same
physical trit undergoes a real NOT. A one-site intervention on that
trit's bit 8 changes the final displayed bit 15 ticks later.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Wheel
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
open Bank (Boot)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700

def switch (x : Row) (j : Int) : Row := fun i=>if i=j-136 then !x i else x i
def input (x : Row) (T : Nat) (w : ListOf) :=
  Meter.mount x T (cap (chain 64 w))
def machine (x : Row) (T : Nat) (w : ListOf) :=
  mount (input x T w) (site T 64 w.length) (epoch T 64 w.length)
def Evidence (x : Row) (j : Int) (v : Bool) :=
  Has x (j-144) 16 (word v) ∧ x (j-136)=(!v) ∧
  Has (frame x 15) (j-168) 16 (trit.state (key v)) ∧ frame x 15 (j-160)=v ∧
  switch x j (j-136)=(!x (j-136)) ∧ (∀i,i≠j-136 → switch x j i=x i) ∧
  frame (switch x j) 15 (j-160)=(!v)
def Runs (z : Row) (T : Nat) (w : ListOf) (v : Bool) :=
  let j := site T 64 w.length
  let r := epoch T 64 w.length
  let n := 64*(count w v).toNat
  let b := value w v
  let y := frame z r
  Okay y j n b ∧
    Has (frame z (r+wait n b)) j 16 (trit.state 2) ∧
    Evidence (frame z (r+poll n)) j b

variable {j : Int} {x : Row} {v : Bool} {T L : Nat} {w : ListOf}

theorem edited (h : Has x (j-168) 40 (join v)) :
    Has (switch x j) (j-168) 40 (join v ^^^ 2^32) := by
  have g : ∀v : Bool,∀i : Fin 40,
      (join v ^^^ 2^32).testBit i.val=
        if i.val=32 then !(join v).testBit i.val else (join v).testBit i.val :=
    by decide +kernel
  intro i l
  rw [g v ⟨i,l⟩,switch]
  change (if i=32 then _ else _) = _
  simp only [h i l]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem cause (h : Has x (j-168) 40 (join v)) : Evidence x j v := by
  have a := (Has.split (n:=24) (m:=16) h).2
  rw [show j-168+↑(24:Nat)=j-144 by omega] at a
  have u := command h
  have b := a 8 (by decide)
  have c := u 8 (by decide)
  rw [show j-144+↑(8:Nat)=j-136 by omega] at b
  rw [show j-168+↑(8:Nat)=j-160 by omega] at c
  refine ⟨a,?_,u,?_,if_pos rfl,fun _ l=>if_neg l,?_⟩
  · rw [←b]; cases v <;> rfl
  · rw [←c]; cases v <;> rfl
  obtain ⟨l,d⟩ := invert v
  have z := clip (edited h) 5 (by omega) 8 (by omega)
  rw [show j-168+↑(8:Nat)=j-160 by omega,d] at z
  exact z.symm

theorem execute (h : Boot x T L v) (l : 0≤count w v) :
    Runs (machine x T w) T w v := by
  obtain ⟨a,u⟩ := across h 64 w l
  have q := installed (Zero.pending u) a
  refine ⟨q,?_,?_⟩
  · rw [Ruler.add]
    exact q.1.2.2
  rw [Ruler.add]
  exact cause q.ready

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Wheel
