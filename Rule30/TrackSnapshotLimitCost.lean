import Rule30.TrackSnapshotLimitCM

/-! Necessary depth and earliest possible detection, for the same
compiled CM2 inputs as the collision theorem. A reader restricted to
a right window of length C + log₂ log₂ W must wait for a sufficiently
large trimmed width W. For the paper's actual reader we exhibit a pair
of opposite raw bits within the scheduled interval. -/
namespace Rule30.TrackSnapshotLimit.Cost
open Rotor.Front.Pair.Compass hiding west
open TrackPairRead.Snapshot.Width
open DoubleRelay.Bobbin.Track (Fixed.source)
open Tape (input)
open CM (row)
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Number of bits counting offset zero. The two inputs agree at
every offset strictly below required y minus one. -/
def required (y : Nat) :=
  max (3*2^y) (3*(input 1 y).length/55)+2

def Within (r : Nat → Nat) (D : List Bool → Bool) : Prop :=
  ∀ u v, u.length=v.length → (∀ i, i<r u.length → cell u i=cell v i) → D u=D v

/-- Every hit of any sound stateless reader must extend beyond the
common observations, even with unrestricted arithmetic on the width. -/
theorem necessary {r : Nat → Nat} {D : List Bool → Bool} {y t : Nat}
    (scope : Within r D) (safe : ∀ u, D (row 0 y u)=false)
    (hit : D (row 1 y t)=true) : required y≤r (row 1 y t).length := by
  obtain ⟨n,d,h,g,_,a⟩ := CM.collision y
  apply Nat.le_of_not_gt
  intro short
  unfold required at short
  have b := scope _ _ (a t).1 (fun i l => (a t).2 i (by omega))
  rw [hit,safe] at b
  contradiction

/-- The earliest tick allowed by the depth bound, with natural
subtraction and rounding upward. -/
def delay (C y : Nat) :=
  (2^(2^(required y-C))-(row 1 y 0).length+1)/2

theorem span (p : CTS.Program) (w : List Bool) (t : Nat) :
    2≤(newest p w t).length ∧ (newest p w t).length=(newest p w 0).length+2*t := by
  simp only [newest,crop,List.length_ofFn,west,Queue.stop]
  omega

theorem waitFor {y t C : Nat} (a : required y≤C+(row 1 y t).length.log2.log2) :
    2^(2^(required y-C))≤(row 1 y t).length ∧ delay C y≤t := by
  have g : 2≤(row 1 y t).length ∧ (row 1 y t).length=(row 1 y 0).length+2*t :=
    span Fixed.source (input 1 y) t
  have b : (row 1 y t).length≠0 := by omega
  have k : 1≤(row 1 y t).length.log2 := (Nat.le_log2 b).mpr g.1
  have h : 2^(2^(required y-C))≤(row 1 y t).length :=
    (Nat.le_log2 b).mp ((Nat.le_log2 (by omega : (row 1 y t).length.log2≠0)).mp (by omega))
  exact ⟨h,by unfold delay;omega⟩

theorem earliest {r : Nat → Nat} {D : List Bool → Bool} {y t C : Nat}
    (scope : Within r D) (safe : ∀ u, D (row 0 y u)=false)
    (cap : ∀ W, r W≤C+W.log2.log2) (hit : D (row 1 y t)=true) :
    2^(2^(required y-C))≤(row 1 y t).length ∧ delay C y≤t :=
  waitFor (Nat.le_trans (necessary scope safe hit) (cap _))

def offset (p : CTS.Program) := (Queue.stop p).toNat+3

/-- At a common width, opposite verdicts imply literal opposite
bits in the interval. The scheduled length is the same on both rows. -/
theorem discrepant (p : CTS.Program) {u v : List Bool} (e : u.length=v.length)
    (hit : currentRow p u=true) (miss : currentRow p v=false) :
    ∃ n j, schedule p u.length=some n ∧ j<n ∧
      u[offset p+j]?=some false ∧ v[offset p+j]?=some true := by
  cases h : schedule p u.length with
  | none => simp [currentRow,h] at hit
  | some n =>
    have f : schedule p v.length=some n := by rwa [←e]
    have no : ¬∀ j, j<n → v[offset p+j]?=some false := by
      intro g
      have b := (interval p v n f).mpr g
      rw [miss] at b
      contradiction
    obtain ⟨j,a⟩ := Classical.not_forall.mp no
    have l : j<n := Nat.lt_of_not_ge fun z => a (fun g => False.elim (Nat.not_lt.mpr z g))
    refine ⟨n,j,rfl,l,(interval p u n h).mp hit j l,?_⟩
    have q : offset p+n≤v.length := fits p _ _ f
    have b : offset p+j<v.length := by omega
    have k : v[offset p+j]?≠some false := fun g => a (fun _ => g)
    rw [List.getElem?_eq_getElem b] at k ⊢
    cases g : v[offset p+j] with
    | false => exact False.elim (k (congrArg some g))
    | true => rfl

theorem negative (y t : Nat) : currentRow Fixed.source (row 0 y t)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.lt_irrefl 0 ((Two.CM.example3_result 0 y).mp
    ((reduction Two.CM.example3 ⟨0,0,y⟩).1.mp ⟨t,h⟩))

theorem positive (y k : Nat) :
    ∃ t, k<t ∧ currentRow Fixed.source (row 1 y t)=true :=
  (reduction Two.CM.example3 ⟨0,1,y⟩).2 k |>.mpr ((Two.CM.example3_result 1 y).mpr (by decide))

/-- For each real positive sample, compare its physical interval with
that of the looping input at the very same width. Some discrepant bit
is at least required y positions deep counting from one. -/
theorem physical {y t : Nat} (hit : currentRow Fixed.source (row 1 y t)=true) :
    let C := offset Fixed.source
    let u := row 1 y t
    ∃ d n j, 0<d ∧ u.length=(row 0 y (d+t)).length ∧
      schedule Fixed.source u.length=some n ∧ j<n ∧ n≤u.length.log2.log2 ∧
      required y≤C+j+1 ∧ u[C+j]?=some false ∧ (row 0 y (d+t))[C+j]?=some true := by
  obtain ⟨m,d,h,g,l,a⟩ := CM.collision y
  obtain ⟨n,j,e,b,u,v⟩ := discrepant Fixed.source (a t).1 hit (negative _ _)
  refine ⟨d,n,j,l,(a t).1,e,b,budget _ _ _ e,?_,u,v⟩
  have s : m<offset Fixed.source+j := by
    apply Nat.lt_of_not_ge
    intro w
    have q := (a t).2 _ w
    simp [cell,u,v] at q
  unfold required
  omega

theorem scheduled {y t : Nat} (hit : currentRow Fixed.source (row 1 y t)=true) :
    let C := offset Fixed.source
    let W := (row 1 y t).length
    (∃ n, schedule Fixed.source W=some n ∧ required y≤C+n ∧ n≤W.log2.log2) ∧
      2^(2^(required y-C))≤W ∧ delay C y≤t := by
  obtain ⟨_,n,_,_,_,e,l,b,h,_⟩ := physical hit
  have r : required y≤offset Fixed.source+n := by omega
  exact ⟨⟨n,e,r,b⟩,waitFor (by omega)⟩

end Rule30.TrackSnapshotLimit.Cost
