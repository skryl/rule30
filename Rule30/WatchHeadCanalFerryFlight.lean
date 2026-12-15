import Rule30.WatchHeadCanalFerryStages

/-! At every relay the original live contact occupies a single
cell. All higher cells may be discarded, independently at each
stage and four ticks into that stage. -/
namespace Rule30.SparseTag.Tide.Ferry
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost)
open Cable.Ferry (Below Transit duration)
open Cable.Dual.Guard (Silent)
open Cable.Latch (reportsPass)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)
def count := K B-u B xs n
def cell (i : Nat) := point B xs n-3*↑i
def flight (i : Nat) := run (sample B xs n b) (11*i)
def finish (i : Nat) := duration (count B xs n-i)+7*u B xs n

variable (a : size xs.length n≤B)
include a

theorem elapsed (i : Nat) (l : i≤count B xs n) :
    time xs n+11*i+finish B xs n i=tempo B := by
  rw [←moment B xs n a,finish,tempo,←Cable.Ferry.fits (fits B xs n)]
  unfold count at l
  unfold duration count
  omega

theorem progress (i : Nat) (l : i≤count B xs n) {z : Row}
    (q : Transit (sample B xs n b) (point B xs n) i z) :
    Below z (run (Cable.Ferry.strip (K B) (u B xs n)) (11*i)) (cell B xs n i) ∧
    z (cell B xs n i)=b := by
  have g := waiting B xs n b a
  have p : Cable.Ferry.port (tempo B) (count B xs n) (7*u B xs n)=point B xs n :=
    Cable.Ferry.portEq (fits B xs n)
  have e := contact B xs n b a
  rw [←p] at q g e
  rw [cell,←p]
  obtain ⟨v,w⟩ := Cable.Ferry.stage l g q
  exact ⟨v,w.trans e⟩

theorem journey (i : Nat) (l : i≤count B xs n) :
    flight B xs n b i (cell B xs n i)=b :=
  (progress B xs n b a i l (Cable.Ferry.natural ..)).2

theorem edits {z : Row} (q : Transit (sample B xs n b) (point B xs n) (count B xs n) z) :
    (Prefix.alarm.eventually z ↔ b=true) ∧ ((∃j,lost z j) ↔ b=true) ∧
    (b=false → Silent z (time xs n+11*count B xs n)) := by
  have h := Cable.Ferry.free (waiting B xs n b a) (fits B xs n) q
  rw [←point,contact B xs n b a] at h
  have e := elapsed B xs n a _ (Nat.le_refl _)
  rw [finish,Nat.sub_self,show duration 0=4 from rfl] at e
  unfold tempo at e
  obtain ⟨x,y⟩ := reportsPass h (by omega)
  refine ⟨x,y,?_⟩
  intro w
  rw [w] at h
  exact h.silent e

theorem decides (i : Nat) (l : i≤count B xs n) {x : Row}
    (h : Below x (flight B xs n b i) (cell B xs n i)) :
    Cable.Dual.Guard.Pass (tempo B) x (finish B xs n i) (x (cell B xs n i)) := by
  have e := (progress B xs n b a i l (Cable.Ferry.natural ..)).1
  have p : Cable.Ferry.port (tempo B) (count B xs n) (7*u B xs n)=point B xs n :=
    Cable.Ferry.portEq (fits B xs n)
  have c : Below x (run (Cable.Ferry.strip (K B) (u B xs n)) (11*i)) (cell B xs n i) :=
    fun j r => (h j r).trans (e j r)
  rw [cell,←p] at c ⊢
  exact Cable.Ferry.stagePass (t:=tempo B) (r:=7*u B xs n) l c

theorem gate (i : Nat) (l : i≤count B xs n) {x : Row}
    (h : Below x (flight B xs n b i) (cell B xs n i)) :
    let v := x (cell B xs n i)
    (Prefix.alarm.eventually x ↔ v=true) ∧ ((∃j,lost x j) ↔ v=true) ∧
    (v=false → Silent x (time xs n+11*i)) := by
  have p := decides B xs n b a i l h
  have e := elapsed B xs n a i l
  obtain ⟨q,r⟩ := reportsPass p (by omega)
  refine ⟨q,r,?_⟩
  intro w
  rw [w] at p
  exact p.silent e

end Rule30.SparseTag.Tide.Ferry
