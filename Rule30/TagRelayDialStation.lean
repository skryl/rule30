import Rule30.TagRelayDialWindow
import Rule30.TagRelayStockAlarm
import Rule30.DoubleTapePentRadixThreeAlarm

/-! Transfer the unphased decoder to arbitrary controls and mixed
finite histories, including a delayed start and accepted pin edits. -/
namespace Rule30.TagRelay.Dial
open HiddenTile.Holly HiddenTile.Holly.Home
open Permit (Trace Cover)

def column (r : Trace) : Column := fun t => r t sensor
def block (r : Trace) (z : Nat) := read (column r) z

variable {r v : Trace} {s : Nat → Value} {x : Row} {n d b z : Nat}
    {i : Value} {p : Radix.Station.Program} {q : Stock.Script}

theorem station (g : Radix.Station.Ready (run x d) p b i) (n : Nat) :
    Segment (column (run x)) (state (Radix.Station.maps p) b i) d n where
  blank k _ := by
    rw [column,run_add,run_add]
    exact (g.after k).round.blank
  stock k _ u h := by
    rw [column,run_add]
    exact g.hears _ _ h

theorem stream (g : Radix.Station.Ready (run x d) p b i) (l : d≤16454) (z : Nat) :
    high (block (run x) z) ↔ state (Radix.Station.maps p) b i (index d z)=4 :=
  (station g z).recover l (by unfold within period;omega)

theorem edited (g : Cover v s) (h : ∀t,r (d+t)=v t) (n : Nat) :
    Segment (column r) s d n where
  blank k _ := by rw [column,h,g.blank k]
  stock k _ u b := by rw [column,h,g.hears k _ b]

theorem finite (g : Stock.History q n v s) (h : ∀t,r (d+t)=v t) :
    Segment (column r) s d n where
  blank k l := by rw [column,h,g.blank l]
  stock k l u b := by rw [column,h,g.hears l _ (Or.inl b)]

theorem beyond (g : Segment (column r) s d n) (l : d≤16454) (b : within d n z)
    (h : d+period*n≤z) : high (block r z) ↔ s n=4 := by
  exact g.test l b (by unfold within mark at *;omega) (by unfold mark period at *;omega)

theorem samePhase {a m u : Nat} {q : Nat → Value}
    (g : Segment (column r) s d n) (f : Segment (column v) q a m)
    (l : d≤16454) (b : within d n z) (l' : a≤16454) (b' : within a m u)
    (h : block r z=block v u) : (period-d+z)%period=(period-a+u)%period := by
  obtain ⟨k,w,_⟩ := g.unique l b
  unfold block at h
  have c := w
  rw [h,f.clock l' b'] at c
  rw [g.clock l b] at w
  unfold period at *;omega

end Rule30.TagRelay.Dial
