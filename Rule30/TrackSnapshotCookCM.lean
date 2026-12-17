import Rule30.TrackSnapshotCook
import Rule30.TrackPairReadSnapshotTheorem
import Rule30.TrackQuorumPursuitSweep

/-! Unanchored occurrence, even arbitrarily late occurrence, disagrees
with the correct current-row verdict on legal CM2 inputs. This also
excludes every finite marker present anywhere on the single-one orbit,
using larger divergent starts when the occurrence is far away. -/
namespace Rule30.TrackSnapshotCook
open Cook (Marker)
open TrackPairRead (height)
open TrackPairRead.Snapshot
open TrackQuorum.Pursuit (wheel revolving)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 500000

def input (p : Two.CM.Table) (s : Two.CM.State) :=
  Fixed.input (Two.CM.program p) (Two.CM.start p s)

def fixed (p : Two.CM.Table) (s : Two.CM.State) :=
  (Width.code Fixed.source).row (input p s)

def twin (p : Two.CM.Table) (s : Two.CM.State) :=
  (Width.code Twin.Fixed.program).row
    (Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s))

/-- The unmodified width observer rejects every row of this concrete
loop, though both literal markers recur jointly at late dates. -/
theorem falseAlarms (x y : Nat) :
    let s : Two.CM.State := ⟨0,x,y⟩
    ¬Two.CM.Terminates wheel s ∧
    (∀t,Width.currentRow Fixed.source (Width.newest Fixed.source (input wheel s) t)=false) ∧
    let j := Width.west Fixed.source (input wheel s)
    ∃ q : Nat, 0<q ∧ ∀ n : Nat,
      spatial.present (fixed wheel s) (73+q*n) (j+11+↑(q*n:Nat)) ∧
      temporal.present (fixed wheel s) (199+q*n) (j+90+↑(q*n:Nat)) := by
  dsimp only
  refine ⟨revolving x y,?_,?_⟩
  · intro t
    apply Bool.eq_false_iff.mpr
    intro a
    exact revolving x y ((Width.reduction wheel ⟨0,x,y⟩).1.mp ⟨t,a⟩)
  exact together Fixed.source (input wheel ⟨0,x,y⟩)

variable {m : Marker}

/-- A single finite occurrence supplies a uniform input-length bound.
There is no relationship required between the source and that occurrence. -/
theorem long (a : m.eventually single) :
    ∃ L : Nat, ∀ (p : CTS.Program) (w : Word), L≤w.length →
      Often m ((Width.code p).row w) := by
  obtain ⟨t,i,h⟩ := a
  refine ⟨(i+↑t+↑m.word.length).toNat,fun p w l => late p w (copy p w h ?_)⟩
  have r : w.length<height w.length :=
    Nat.lt_of_le_of_lt (show w.length≤3*w.length by omega) Nat.lt_two_pow_self
  have v := Nat.le_mul_of_pos_left (height w.length)
    (Nat.mul_pos (by decide : 0<30) (TrackFlag.Glide.pos p))
  omega

/-- Both compiler choices contain the marker for every sufficiently
large initial X counter, with a common threshold for all programs. -/
theorem large (a : m.eventually single) :
    ∃ L : Nat, ∀ (p : Two.CM.Table) (s : Two.CM.State), L≤s.x →
      Often m (fixed p s) ∧ Often m (twin p s) := by
  obtain ⟨L,f⟩ := long a
  refine ⟨L,fun p s h => ⟨f Fixed.source (input p s) ?_,
    f Twin.Fixed.program (Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)) ?_⟩⟩
  · exact Nat.le_trans h (TrackBeacon.Extent.fixed (Two.CM.program p) (Two.CM.start p s))
  exact Nat.le_trans h (TrackBeacon.Extent.small (Two.CM.program p) (Two.CM.start p s))

def Fails (m : Marker) (board : Two.CM.Table → Two.CM.State → Row) :=
  (¬∀ p s, Two.CM.Terminates p s ↔ m.eventually (board p s)) ∧
  (¬∀ p s, Two.CM.Terminates p s ↔ Often m (board p s))

theorem wrong {board : Two.CM.Table → Two.CM.State → Row} {x y : Nat}
    (a : Often m (board wheel ⟨0,x,y⟩)) : Fails m board := by
  obtain ⟨t,i,_,d⟩ := a 0
  exact ⟨fun h => revolving x y ((h _ _).mpr ⟨t,i,d⟩),
    fun h => revolving x y ((h _ _).mpr a)⟩

theorem excludes (a : m.eventually single) : Fails m fixed ∧ Fails m twin := by
  obtain ⟨L,f⟩ := large a
  obtain ⟨b,c⟩ := f wheel ⟨0,L,0⟩ (Nat.le_refl _)
  exact ⟨wrong (board:=fixed) (x:=L) (y:=0) b,wrong (board:=twin) (x:=L) (y:=0) c⟩

theorem literal : (Fails spatial fixed ∧ Fails spatial twin) ∧
    (Fails temporal fixed ∧ Fails temporal twin) :=
  ⟨excludes ⟨_,_,row⟩,excludes ⟨_,_,column⟩⟩

end Rule30.TrackSnapshotCook
