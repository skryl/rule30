import Rule30.TrackLyricWestStationLedger

/-! A stationary two-site receiver. Each tick pushes the raw sites
0 and 1 through one finite diagonal of the past light cone. A cell
of this memory uses only the preceding column and the newly updated
cell immediately before it. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1300000

abbrev Pair := Bool × Bool
abbrev Slice := Nat → Pair
def blank : Pair := (false,false)
def signal (x : Row) (t : Nat) : Pair := (run x t 0,run x t 1)
def gate (a b : Pair) : Pair := (a.1 ^^ (b.1 || b.2),b.1)
def sweep (z : Pair) (v : Slice) : Slice
  | 0 => z
  | d+1 => gate (sweep z v d) (v d)
def record (s : Nat → Pair) : Nat → Slice
  | 0 => fun d => if d=0 then s 0 else blank
  | t+1 => fun d => if d≤t+1 then sweep (s (t+1)) (record s t) d else blank

variable {t d m : Nat} {x : Row} {s : Nat → Pair}

theorem base (s : Nat → Pair) (t : Nat) : record s t 0=s t := by
  cases t <;> simp [record,sweep]

theorem outside (a : t<d) : record s t d=blank := by
  cases t with
  | zero => simp [record, show d≠0 by omega]
  | succ t => simp [record, show ¬d≤t+1 by omega]

theorem edgeStep (s : Nat → Pair) (a : d≤t) :
    record s (t+1) (d+1)=gate (record s (t+1) d) (record s t d) := by
  simp only [record,if_pos a,if_pos (by omega : d+1≤t+1),if_pos (by omega : d≤t+1),sweep]

theorem raw (x : Row) (a : d≤t) :
    record (signal x) t d=(run x (t-d) (-↑d),run x (t-d) (-↑d+1)) := by
  induction d generalizing t with
  | zero => simp [base,signal]
  | succ d ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [edgeStep _ (by omega),ih (by omega),ih (by omega),
        show t+1-d=t-d+1 by omega,show t+1-(d+1)=t-d by omega,gate,run,step,localRule]
      simp [show -(↑d+1:Int)=-↑d-1 by omega]

theorem beyond (e : Center.Edge x (-↑m)) (a : t+m+1<2*d) :
    record (signal x) t d=blank := by
  by_cases l : d≤t
  · rw [raw x l,(e.after (t-d)).2 _ (by omega),(e.after (t-d)).2 _ (by omega)]
    rfl
  exact outside (by omega)

/-- Once the edge is in range no further timer or clipping is required.
This also justifies a finite scan that retains entries through the last
nonblank pair, plus one fresh pair on each update. -/
theorem onward (e : Center.Edge x (-↑m)) (l : m≤t) :
    record (signal x) (t+1)=sweep (signal x (t+1)) (record (signal x) t) := by
  funext d
  induction d with
  | zero => rw [base,sweep]
  | succ d ih =>
    by_cases a : d≤t
    · rw [edgeStep _ a,sweep,ih]
    rw [sweep,←ih,outside (by omega : t<d),outside (by omega : t+1<d+1)]
    by_cases b : d=t+1
    · subst d
      rw [raw x (Nat.le_refl _),Nat.sub_self,gate,run,e.2 _ (by omega)]
      rfl
    rw [outside (by omega : t+1<d)]
    rfl

end Rule30.TrackLyric.West.Probe
