import Rule30.WatchHeadSirenPort
import Rule30.CompassQueueSpliceRun

/-! Any already mounted receiver can be used at its true launch age.
The zero-phase calibration is computed per ray. No waiting period,
negative-time oracle or assumption about the mount at startup is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

variable (s : Splice)

def precision (i : Int) := (s.q.source-i).toNat+1

theorem deep (i : Int) : s.tap (precision s i)<i := by
  have h (k : Nat) : s.tap k+↑k<s.q.source := by
    induction k with
    | zero => rw [Int.natCast_zero,Int.add_zero];exact s.below _
    | succ k ih => have a := s.decrease k;omega
  have u := h (precision s i)
  unfold precision at *
  omega

/-- A bit of the calibration at age zero, using only the mounted row. -/
def datum (i : Int) := s.row (s.shift (precision s i)) i

theorem coherent {i : Int} {j k : Nat} (h : s.tap j<i) (g : s.tap k<i) :
    s.row (s.shift j) i=s.row (s.shift k) i := by
  have u := s.periodic (s.shift j) k (s.E+1) i g
  have v := s.periodic (s.shift k) j (s.E+1) i h
  rw [←s.origin] at u v
  rw [←u,←v,show s.shift j+(s.E+s.shift k)=s.shift k+(s.E+s.shift j) by omega]

theorem common {j : Nat} (t : Nat) (i : Int) (h : s.tap j<i) :
    frame (datum s) t i=frame (s.row (s.shift j)) t i := by
  apply Ruler.same _ t i (Int.le_refl _)
  intro r p
  exact coherent s (deep s r) (by omega)

theorem aged (n : Nat) :
    s.q.after (datum s) (s.E+n)=s.row n := by
  funext i
  let j := precision s i
  have h := deep s i
  change s.tap j<i at h
  change frame (datum s) (s.q.P*(s.E+n)) i=_
  rw [common s _ i h]
  change s.q.after (s.row (s.shift j)) (s.E+n) i=_
  rw [←s.add,show s.shift j+(s.E+n)=n+2^j*(s.E+1) by rw [←s.origin];omega,
    s.periodic _ _ _ _ h]

theorem zeroBand (i : Int) (h : s.q.tap s.k≤i) :
    datum s i=s.q.stream 0 i := by
  have g : s.tap (s.k+1)<i := by
    have b := s.decrease s.k
    rw [s.early s.k (Nat.le_refl _)] at b
    omega
  rw [datum,coherent s (deep s i) g,s.preserved _ _ h,s.origin]
  have v : s.q.tap (s.k+1)<i := Int.lt_of_lt_of_le (s.q.decreasing (Nat.lt_succ_self _)) h
  simpa only [Nat.zero_add] using s.q.periodic 0 (s.k+1) (s.E+1) i v

theorem point (j : Nat) :
    Rightmost (s.q.after (datum s) (2^j)) (datum s) (s.tap j) := by
  have h (i : Int) (hi : s.tap j≤i) :
      s.q.after (datum s) (2^j) i=s.row (s.shift (j+1)+2^j) i ∧
      datum s i=s.row (s.shift (j+1)) i := by
    have v : s.tap (j+1)<i := Int.lt_of_lt_of_le (s.decrease j) hi
    exact ⟨by rw [s.add];exact common s _ i v,coherent s (deep s i) v⟩
  have p := s.front (s.shift (j+1)) j
  constructor
  · obtain ⟨a,b⟩ := h _ (Int.le_refl _)
    rw [a,b]
    exact p.1
  intro i hi
  obtain ⟨a,b⟩ := h i (Int.le_of_lt hi)
  rw [a,b,p.2 i hi]

theorem place (j : Nat) : s.tap j≤s.q.tap 0 := by
  have z := s.early 0 (Nat.zero_le _)
  by_cases u : j=0
  · rw [u,z];exact Int.le_refl _
  have := s.decreasing (show 0<j by omega)
  omega

def origin : Splice where
  u := datum s
  q := s.q
  E := 0
  k := 0
  h := by
    intro i h
    have l := place s s.k
    rw [s.early _ (Nat.le_refl _)] at l
    exact zeroBand s i (Int.le_trans l h)
  B j := (s.q.tap 0-s.tap j).toNat
  L j := by
    rw [show s.q.tap 0-↑(s.q.tap 0-s.tap j).toNat=s.tap j by have := place s j;omega]
    exact (point s j).1

theorem aligned (n : Nat) : (origin s).row (s.E+n)=s.row n := aged s n

theorem sameTap (j : Nat) : (origin s).tap j=s.tap j := by
  have u := (origin s).change j
  have v := point s j
  rcases Int.lt_trichotomy ((origin s).tap j) (s.tap j) with a|a|a
  · exact False.elim (v.1 (u.2 _ a))
  · exact a
  exact False.elim (u.1 (v.2 _ a))

theorem loaded {w : Word} (h : s.E=launch 0 w) : (origin s).deck 0 w=s.u := by
  rw [Splice.deck,←h,←Nat.add_zero s.E,aligned,s.zero]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
