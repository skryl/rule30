import Rule30.CompassQueueFlareBeaconCode

/-! The three appends on 11 as commands of one actual raw
observer. Both the direct sensor and the westward sender use
these same waits. Only the clock installation changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Pulse (Word)
open Fast (Clock shape fetchRaw)
open Focus.Path (state elapsed)

def Write (k : Nat) (c : Clock) (i n : Nat) (u v : Word) :=
  let y := c.row n
  elapsed (program k) (input true) i=n ∧
  c.parse y (3*i) (true::u)=true ∧
  fetchRaw [1,1,k,0] (c.table ([1,1,k,0]:List Nat).sum y) (3*i)=v ∧
  (∀ t,c.RawMove [1,1,k,0] y t ↔ t=skip (3*i) true+2^(limit (3*i+3) u)*Queue.body v) ∧
  (state (program k) (input true) (i+1)).tape=u++v

variable {k : Nat} {c : Clock}

theorem writeAt (g : c.Loaded (program k)) (z : c.E=launch 0 (input true))
    {i n : Nat} {u v : Word} (l : i<3)
    (a : (state (program k) (input true) i).tape=true::u)
    (f : production (program k) (3*i) true=v)
    (h : (state (program k) (input true) (i+1)).tape=u++v)
    (e : launch 0 (input true)+n=launch (3*i) (true::u)) : Write k c i n u v := by
  have q := (Focus.Path.reaches (p:=program k) (w:=input true) (k:=i)
    (fun j r => (path k true j (by omega)).1)).2
  rw [a,←e] at q
  rw [←z] at e
  refine ⟨Nat.add_left_cancel q,(c.parsed e ..).mpr ⟨rfl,rfl⟩,?_,?_,h⟩
  · rw [←shapeEq,c.rawRead g,Fast.fetched]
    exact f
  intro t
  rw [←shapeEq,c.rawMove g e,←f]
  rfl

def Writes (k : Nat) (c : Clock) :=
  Write k c 0 0 [true] [true] ∧ Write k c 1 385 [true] [true] ∧
  Write k c 2 3465 [true] (zeros k)

theorem writes (g : c.Loaded (program k)) (z : c.E=launch 0 (input true)) :
    Writes k c := by
  refine ⟨writeAt g z (by decide) rfl rfl rfl (by decide),
    writeAt g z (by decide) rfl rfl rfl (by decide),
    writeAt g z (by decide) rfl rfl rfl (by decide)⟩

theorem directWrites (k : Nat) : Writes k (clock k true) := writes (loaded ..) rfl

theorem westWrites (k m : Nat) : Writes k (West.reader k m true) :=
  writes (West.loaded ..) rfl

theorem remaining (k : Nat) : ticks k=6930+(128+8192*Queue.body (zeros k)) := by
  unfold ticks;omega

theorem lastDuration (k : Nat) (n : Nat) :
    (clock k true).RawMove [1,1,k,0] ((clock k true).row 3465) n ↔
    n=64+4096*Queue.body (zeros k) :=
  (directWrites k).2.2.2.2.2.1 n

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
