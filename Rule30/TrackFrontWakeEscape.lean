import Rule30.TrackFrontWakeResult
import Rule30.QueueVetoFuseTrackVelocityTail

namespace Rule30.TrackFront.Wake
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Edge)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {a d e i j p q m : Int} {t : Nat}

/-! No spatially ultimately periodic row can occur as a late
limit of quiet gate observations. The gate need not have a
periodic east at the start. -/

open Tower (Quiet)
open QueueVeto.FuseTrack.Velocity (Eastern)

variable {y : Row} {P : Nat}

def Approaches (x y : Row) := ∀l r : Int, ∀T : Nat,
  ∃ t, T≤t ∧ ∀ i, l≤i → i≤r → run x t i=y i

theorem different (h : Quiet x a) (u : Eastern y d P)
    (b : horizon a d ↑P≤t) :
    ∃i,d≤i ∧ i≤endAt a d ↑P+↑P ∧ run x t i ≠ y i := by
  apply Classical.byContradiction
  intro g
  have s := u.1
  have c : ∀i,d≤i → i≤endAt a d ↑P+↑P → run x t i=y i := by
    intro i l r
    exact Classical.byContradiction (fun n => g ⟨i,l,r,n⟩)
  apply missing (by omega) h b
  intro i l r
  rw [c _ (by omega) (by omega),c _ l (by omega),u.2 i l]

theorem escape (h : Quiet x a) (u : Eastern y d P) : ¬Approaches x y := by
  intro w
  obtain ⟨t,l,b⟩ := w d (endAt a d ↑P+↑P) (horizon a d ↑P)
  obtain ⟨i,g,k,y⟩ := different h u l
  exact y (b i g k)

open Coupler.Wicket (Low FirstLow Ready firstLow)
open QueueVeto.FuseLine (First)

theorem released (s : 0<p) (h : Ready x a) (l : horizon a d p≤t)
    (r : Tile (run x t) d (endAt a d p) p) :
    ∃k,11*k+span a d≤t ∧ FirstLow x a k := by
  have g : ∃j,11*j+span a d≤t ∧ Low x a j := by
    apply Classical.byContradiction
    intro b
    exact safe s h l (fun j y z => b ⟨j,y,z⟩) r
  obtain ⟨j,c,y⟩ := g
  obtain ⟨k,v⟩ := firstLow (x:=x) (a:=a) ⟨j,y⟩
  have e : k≤j := by
    by_cases z : k≤j
    · exact z
    exact False.elim (v.2 j (by omega) y)
  exact ⟨k,by omega,v⟩

theorem alarm (s : 0<p) (h : Ready x a) (l : horizon a d p≤t)
    (u : a+3≤d) (r : Tile (run x t) d (endAt a d p) p) :
    ∃v≤t, First x (a-14) v := by
  obtain ⟨k,b,g⟩ := released s h l r
  obtain ⟨v,e,j,_⟩ := Coupler.Wicket.timed (i:=a-14) h (by omega) (by omega) g
  unfold span at b
  exact ⟨v,by omega,j⟩

end Rule30.TrackFront.Wake
