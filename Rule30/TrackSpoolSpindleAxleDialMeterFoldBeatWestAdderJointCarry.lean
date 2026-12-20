import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderShift

/-! The same cell reports a zero test and starts a second complete addition. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 5600
set_option maxHeartbeats 2250000

def install (l : List Op) : Row := fun i =>
  if i≤0 then Three.tape l i else decide (i=5 ∨ i=6)
def plan (w v : Word) := start w++(compute w++carryIn v)
def seed (w v : Word) := install (plan w v)
def date (w : Word) := 6*w.length+12

variable {x : Row} {t : Nat} {l : List Op} {v w : Word} {b h : Bool}

theorem ready (l : List Op) : Slot (install l) 0 l (entry false false) := by
  rw [Slot,show ray (install l) 0=install l by funext j;simp [ray,Rule30.run]]
  exact ⟨⟨fun _ a=>if_pos a,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem Slot.replace (g : Slot x t l (entry b h)) (d : Bool) :
    Slot (alter x t 8 d) 0 l (entry b d) := by
  have z := sites x t 8 d
  exact ⟨⟨fun i a=>(z.2 i (by omega)).trans (g.west.left i a),
    (z.2 _ (by decide)).trans g.west.a,(z.2 _ (by decide)).trans g.west.b,
    (z.2 _ (by decide)).trans g.west.d,(z.2 _ (by decide)).trans g.west.result⟩,
    (z.2 _ (by decide)).trans g.a,(z.2 _ (by decide)).trans g.b,
    (z.2 _ (by decide)).trans g.d,z.1⟩

theorem Slot.issue (g : Slot x t (carryIn v) (entry false h)) :
    flag x t=h ∧ flag x (t+3)=(!h) ∧
    upper x (t+3) v.length=first v+second v+(!h).toNat :=
  ⟨g.raw.2,g.invert.flag,g.invert.add⟩

theorem Slot.change (g : Slot x t (carryIn v) (entry false h)) (d : Bool) :
    let i : Int := 8-↑t
    let y := Guard.trial x t i d
    y i=d ∧ (∀j,j≠i → y j=Rule30.run x t j) ∧
    Rule30.run y 3 (i-3)=(!d) ∧
    upper (alter x t 8 d) 3 v.length=first v+second v+(!d).toNat := by
  have z := (g.replace d).issue
  have e := z.2.1
  rw [flag,location,show (8:Int)-↑(t+(0+3):Nat)=8-↑t-3 by omega] at e
  exact ⟨if_pos rfl,fun _ j=>if_neg j,e,z.2.2⟩

theorem Slot.flipped (g : Slot x t (carryIn v) (entry false h)) :
    upper (alter x t 8 (!(flag x t))) 3 v.length≠upper x (t+3) v.length := by
  rw [g.issue.1,(g.change (!h)).2.2.2,g.issue.2.2]
  cases h <;> simp

theorem run (w v : Word) :
    let x := seed w v
    let s := date w
    score x 6 w.length=first w+second w ∧
    flag x s=decide (first w+second w≠0) ∧
    upper x (s+3) v.length=first v+second v+(decide (first w+second w=0)).toNat ∧
    upper (alter x s 8 (!(flag x s))) 3 v.length≠upper x (s+3) v.length := by
  have a : Slot (seed w v) 0 (start w++(compute w++carryIn v)) (entry false false) :=
    ready (plan w v)
  obtain ⟨f,g⟩ := a.launch
  rw [Nat.zero_add] at g
  refine ⟨f,g.issue.1,?_,g.flipped⟩
  simpa [date] using g.issue.2.2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
