import Rule30.CompassBellSyncMark

/-!
One instantaneous row. A probe begins at the source. A second
head holds the previous record as its displacement to the right
of the local marker. On each left move of the probe the second
head moves left unless it sees zero. Both return to the right
together. The only bit retained during the descent records
whether the second head ever had to stay.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open HeadPilot (q live)
open Ring.Peak (level tapped)

def dec (x : Row) (i : Int) := if zero x i then i else i-1

inductive Back (x : Row) : Int → Int → Int → Int → Prop
  | rest {i j} : x i=true → Back x i j i j
  | right {i j k l} : x i=false → Back x (i+1) (j+1) k l → Back x i j k l

inductive Probe (x : Row) : Int → Int → Bool → Int → Int → Bool → Prop
  | turn {i j w k l} : x (i-1)=true → Back x i (dec x j+1) k l →
      Probe x i j w k l (w || zero x j)
  | left {i j w k l b} : x (i-1)=false →
      Probe x (i-1) (dec x j) (w || zero x j) k l b → Probe x i j w k l b

variable {x : Row} {i j k l e f : Int} {b c w : Bool} {s u : Nat}

theorem Back.unique (h : Back x i j k l) (r : Back x i j e f) : k=e ∧ l=f := by
  induction h with
  | rest t =>
    cases r with
    | rest => exact ⟨rfl,rfl⟩
    | right g _ => simp [t] at g
  | right t _ ih =>
    cases r with
    | rest g => simp [t] at g
    | right _ a => exact ih a

theorem Probe.unique (h : Probe x i j w k l b) (r : Probe x i j w e f c) :
    k=e ∧ l=f ∧ b=c := by
  induction h with
  | turn t a =>
    cases r with
    | turn _ d => exact ⟨(a.unique d).1,(a.unique d).2,rfl⟩
    | left g _ => simp [t] at g
  | left t _ ih =>
    cases r with
    | turn g _ => simp [t] at g
    | left _ a => exact ih a

private theorem returnHome (s : Nat) {i j : Int} (a : i≤q.source)
    (z : ∀ k, i≤k → k<q.source → live s k=false) :
    Back (live s) i j q.source (j+q.source-i) := by
  by_cases g : i=q.source
  · rw [g,Int.add_sub_cancel]
    exact .rest (Heads.source s)
  refine .right (z i (Int.le_refl _) (by omega)) ?_
  rw [show j+q.source-i=j+1+q.source-(i+1) by omega]
  exact returnHome s (by omega) (fun k m => z k (by omega))
termination_by (q.source-i).toNat
decreasing_by omega

private theorem inward {i j : Int} (w : Bool) (a : l<i) (m : i≤q.source) (v : 6≤j)
    (one : live s l=true) (z : ∀ k, l<k → k<q.source → live s k=false) :
    Probe (live s) i j w q.source (max (j+q.source-i) (6+q.source-l))
      (w || decide (j-6<i-l)) := by
  by_cases e : i-1=l
  · have f : dec (live s) j+1+q.source-i=max (j+q.source-i) (6+q.source-l) := by
      rw [dec,here s v]
      split <;> simp_all only [decide_eq_true_eq] <;> omega
    have g : decide (j-6<i-l)=zero (live s) j := by
      rw [here s v,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      omega
    rw [g,←f]
    exact .turn (by rw [e,one]) (returnHome s m (fun k d => z k (by omega)))
  have h : 6≤dec (live s) j := by
    rw [dec,here s v]
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  have g := inward (w || zero (live s) j) (show l<i-1 by omega) (by omega) h one z
  have pos : max (dec (live s) j+q.source-(i-1)) (6+q.source-l)=
      max (j+q.source-i) (6+q.source-l) := by
    rw [dec,here s v]
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  have flag : ((w || zero (live s) j) || decide (dec (live s) j-6<i-1-l))=
      (w || decide (j-6<i-l)) := by
    rw [dec,here s v]
    by_cases y : j=6
    · simp [y,show (0:Int)<i-l by omega]
    simp only [decide_eq_false y,Bool.or_false,ite_false,Bool.false_eq_true]
    rw [show decide (j-1-6<i-1-l)=decide (j-6<i-l) by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];omega]
  rw [pos,flag] at g
  exact .left (z _ (by omega) (by omega)) g
termination_by (i-l).toNat
decreasing_by omega

def depth (s : Nat) := 6+q.source-q.tap (level s)

def measure (x : Row) (j k : Int) (b : Bool) :=
  ∃ i, Probe x q.source j false i k b

theorem deep (s : Nat) : 6<depth s := by
  have := q.geometry (level s)
  unfold depth
  omega

theorem total (a : 0<s) (v : 6≤j) :
    Probe (live s) q.source j false q.source (max j (depth s)) (decide (j<depth s)) := by
  have h := tapped a
  have g := q.geometry (level s)
  have f := inward false (show q.tap (level s)<q.source by omega) (Int.le_refl _) v
    h.2 ((q.blank ..).mp h.1).2
  rw [Int.add_sub_cancel,Bool.false_or] at f
  rw [depth,show decide (j<6+q.source-q.tap (level s))=decide (j-6<q.source-q.tap (level s)) by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];omega]
  exact f

theorem measured (a : 0<s) (v : 6≤j) :
    measure (live s) j k b ↔ k=max j (depth s) ∧ b=decide (j<depth s) := by
  constructor
  · rintro ⟨_,h⟩
    exact (h.unique (total a v)).2
  rintro ⟨rfl,rfl⟩
  exact ⟨_,total a v⟩

theorem compare (s u : Nat) : depth s<depth u ↔ level s<level u := by
  rw [depth,depth]
  constructor
  · intro h
    rcases Nat.lt_trichotomy (level s) (level u) with e|e|e
    · exact e
    · rw [e] at h;omega
    have := q.decreasing e
    omega
  intro h
  have := q.decreasing h
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
