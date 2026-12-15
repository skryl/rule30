import Rule30.CompassGrowthCounterGuardWord

/-!
The launch can be translated arbitrarily far left. A fixed observer
first shifts each raw crop right by its own radius. This needs no
supplied distance, absolute clock, or persistent coordinate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Clock (Crop Covers Stream Motion Top Edited after align)
open Clock.Walker (fire)
open Ruler (frame)

def center (s : Nat → Crop) (i : Nat) := Clock.translate (s i) (s i).radius
def retreat (s : Crop) (d : Nat) : Crop := ⟨left s.data d,s.radius+d⟩

variable {s : Nat → Crop} {x : Row} {u d : Nat}

theorem retreated (a : Stream s x) (d : Nat) :
    Stream (fun i => retreat (s i) d) (left x d) := by
  intro t
  rw [run_left]
  refine ⟨congrArg (fun y => left y d) (a t).1,?_⟩
  intro i h
  change i< -↑((s t).radius+d:Nat) ∨ ↑((s t).radius+d:Nat)<i at h
  exact (a t).2 (i+↑d) (by omega)

theorem centered (a : Stream s (left (Clock.shift x u) d)) (h : Top x) :
    Motion (center s) x := by
  intro t
  let r := (s t).radius
  let j : Int := ↑u+↑t-↑d
  have b := a t
  rw [run_left,Clock.shifted] at b
  have e : (s t).data j=true := by
    rw [b.1]
    change run x t (j+↑d-↑u)=_
    rw [show j+↑d-↑u=0+↑t by unfold j;omega]
    exact (h.after t).1
  have l : -(r:Int)≤j := by
    by_cases f : -(r:Int)≤j
    · exact f
    rw [b.2 _ (Or.inl (by unfold r at f;omega))] at e
    contradiction
  refine ⟨(j+↑r).toNat,?_,?_⟩
  · funext i
    change (s t).data (i-↑r)=_
    rw [b.1]
    change run x t (i-↑r+↑d-↑u)=run x t (i-↑(j+↑r).toNat+↑t)
    rw [show i-↑r+↑d-↑u=i-↑(j+↑r).toNat+↑t by unfold j at *;omega]
  intro i f
  change i< -↑(r+r:Nat) ∨ ↑(r+r:Nat)<i at f
  exact b.2 (i-↑r) (by unfold r at *;omega)

variable {k : Nat} (p : Program k) (c : State k) (d : Nat)

theorem support : Scale.Fresh.Ready (initial p c).data (-↑(initial p c).bound) := by
  have g := Clock.Cursor.seed p c
  rw [prepare,started] at g
  exact g

def sample (i : Nat) := retreat (Clock.sample (initial p c) i) d

theorem stream : Stream (sample p c d) (seed p c d) := by
  rw [seed,translated,prepare]
  exact retreated (Clock.stream (support p c)) _

theorem motion (a : Stream s (seed p c d)) : Motion (center s) (initial p c).data := by
  have g : Clock.shift (initial p c).data 0=(initial p c).data := by
    funext j
    simp [Clock.shift]
  rw [seed,translated,prepare,←g] at a
  exact centered a (Clock.upper p c)

theorem exact (a : Stream s (seed p c d)) (i : Nat) :
    fire (center s i) (Clock.Walker.track (center s) i)=true ↔
      ∃ n, i=stamp p c n ∧ Two.stopped p (source p c n) := by
  have y := motion p c d a
  have r : Clock.Walker.Clear (center s) := by
    intro j _ g _
    exact Clock.Walker.readback y (Clock.upper p c) (support p c) j g
  rw [Clock.Walker.coincide r]
  simpa only [Clock.date,Nat.zero_add,stamp] using
    Clock.all_ticks (installed p c) y (Clock.upper p c) (g:=0) (Ruler.origin _).symm i

theorem equivalent (a : Stream s (seed p c d)) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ i, fire (center s i) (Clock.Walker.track (center s) i)=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(exact p c d a _).mpr ⟨n,rfl,h⟩⟩
  rintro ⟨i,y⟩
  obtain ⟨n,_,h⟩ := (exact p c d a i).mp y
  exact ⟨n,h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
