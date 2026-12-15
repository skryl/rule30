import Rule30.CompassBellDuetVisit

/-!
A local scan with two or three read-only heads. Move left together
from the source ray. Compare x and y while the last head z sees
zeros. On the first one, save the bit of x, then move right together
until the next one of z. No head tests a position or distance.

With two heads, y and z are the same head. The scan then distinguishes
a strictly longer blank run from one of at least the same length.
With three heads, the same scan compares a variable band of two rows.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads
open HeadPilot (q live)
open Ring.Peak (level gap tapped)

inductive Home (z : Row) : Int → Int → Prop
  | here {i} : z i=true → Home z i i
  | right {i j} : z i=false → Home z (i+1) j → Home z i j

abbrev Result := Bool × Bool

inductive Scan (x y z : Row) : Int → Bool → Result → Int → Prop
  | turn {i b j} : z i=true → Home z (i+1) j → Scan x y z i b (b,x i) j
  | left {i b r j} : z i=false →
      Scan x y z (i-1) (b && (x i==y i)) r j → Scan x y z i b r j

def inspect (x y z : Row) (r : Result) :=
  ∃ j, Scan x y z (q.source-1) true r j

variable {x y z : Row} {i j k d : Int} {r v : Result} {b : Bool}

theorem Home.unique (a : Home z i j) (c : Home z i k) : j=k := by
  induction a with
  | here h =>
    cases c with
    | here => rfl
    | right g _ => simp [h] at g
  | right h _ ih =>
    cases c with
    | here g => simp [h] at g
    | right _ g => exact ih g

theorem Scan.unique (a : Scan x y z i b r j) (c : Scan x y z i b v k) : r=v ∧ j=k := by
  induction a with
  | turn h u =>
    cases c with
    | turn _ w => exact ⟨rfl,u.unique w⟩
    | left g _ => simp [h] at g
  | left h _ ih =>
    cases c with
    | turn g _ => simp [h] at g
    | left _ g => exact ih g

private theorem back {i : Int} (hi : i≤q.source) (one : z q.source=true)
    (zero : ∀ a, i≤a → a<q.source → z a=false) : Home z i q.source := by
  by_cases e : i=q.source
  · subst i;exact .here one
  exact .right (zero i (Int.le_refl _) (by omega))
    (back (by omega) one (fun a h => zero a (by omega)))
termination_by (q.source-i).toNat
decreasing_by omega

private theorem away {i : Int} (x y : Row) (b : Bool) (lo : d≤i) (one : z d=true)
    (zero : ∀ a, d<a → a≤i → z a=false) (home : Home z (d+1) q.source) :
    ∃ r, Scan x y z i b r q.source ∧
      (r.1=true ↔ b=true ∧ ∀ a, d<a → a≤i → x a=y a) ∧ r.2=x d := by
  by_cases e : d=i
  · subst i
    exact ⟨_,.turn one home,⟨fun h => ⟨h,by intros;omega⟩,fun h => h.1⟩,rfl⟩
  obtain ⟨r,h,g,c⟩ := away x y (b && (x i==y i)) (show d≤i-1 by omega)
    one (fun a u v => zero a u (by omega)) home
  refine ⟨r,.left (zero _ (by omega) (Int.le_refl _)) h,?_,c⟩
  rw [g,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,t⟩,f⟩
    refine ⟨a,fun l u v => ?_⟩
    by_cases eq : l=i
    · rwa [eq]
    exact f _ u (by omega)
  rintro ⟨a,f⟩
  exact ⟨⟨a,f _ (by omega) (Int.le_refl _)⟩,fun j u v => f _ u (by omega)⟩
termination_by (i-d).toNat
decreasing_by omega

variable {s t u : Nat}

theorem source (s : Nat) : live s q.source=true :=
  ((q.blank ..).mp ((Ring.reset s 0).mpr (by simp))).1

theorem total (x y : Row) (a : 0<u) :
    ∃ r, Scan x y (live u) (q.source-1) true r q.source ∧
      (r.1=true ↔ ∀ i, q.tap (level u)<i → i<q.source → x i=y i) ∧
      r.2=x (q.tap (level u)) := by
  have h := tapped a
  have f := (q.blank ..).mp h.1
  have g := q.geometry (level u)
  obtain ⟨r,v,l,e⟩ := away x y true (show q.tap (level u)≤q.source-1 by omega) h.2
    (fun i m n => f.2 i m (by omega))
    (back (by omega) f.1 (fun i m => f.2 i (by omega)))
  exact ⟨r,v,l.trans ⟨fun h i m n => h.2 i m (by omega),
    fun h => ⟨rfl,fun i m n => h i m (by omega)⟩⟩,e⟩

theorem returned (a : 0<u) (h : Scan x y (live u) (q.source-1) true r j) :
    j=q.source := by
  obtain ⟨_,g,_⟩ := total x y a
  exact (h.unique g).2

theorem checked (a : 0<u) (h : inspect (live s) (live t) (live u) r) :
    (r.1=true ↔ q.matchesAt (live s) (live t) (level u)=true) ∧
      r.2=live s (q.tap (level u)) := by
  obtain ⟨_,g,f,e⟩ := total (live s) (live t) a
  obtain ⟨_,c⟩ := h
  rw [(c.unique g).1,q.band]
  refine ⟨f.trans ?_,e⟩
  constructor
  · intro h i m n
    by_cases w : i=q.source
    · rw [w,source,source]
    exact h _ m (by omega)
  exact fun h i m n => h i m (by omega)

theorem threshold (a : 0<u) (h : inspect (live s) (live u) (live u) r) :
    r.1=true ↔ gap u ∣ s := by
  rw [(checked a h).1,q.band,gap,←Ring.reset]
  change _ ↔ q.matchesAt (live s) (q.stream 0) (level u)=true
  rw [q.band]
  have g := (q.band ..).mp (tapped a).1
  constructor
  · exact fun f i m n => (f i m n).trans (g i m n)
  exact fun f i m n => (f i m n).trans (g i m n).symm

theorem strict (b : 0<s) (a : 0<u) (h : inspect (live s) (live u) (live u) r) :
    (r.1 && !r.2)=true ↔ level u<level s := by
  rw [Bool.and_eq_true,Bool.not_eq_true',threshold a h,(checked a h).2,gap,
    Ring.Peak.divides b]
  constructor
  · rintro ⟨lo,v⟩
    have e := (tapped b).2
    by_cases eq : level u=level s
    · rw [eq,e] at v;contradiction
    omega
  intro lo
  have g := q.geometry (level u)
  exact ⟨Nat.le_of_lt lo,((q.blank ..).mp (tapped b).1).2 _ (q.decreasing lo) (by omega)⟩

theorem agrees (a : 0<u) (e : s≤t) (h : inspect (live s) (live t) (live u) r) :
    r.1=true ↔ gap u ∣ t-s := by
  rw [(checked a h).1,Ring.same,q.band]
  have g := q.period s (t-s) (level u)
  rw [Nat.add_sub_of_le e,q.band] at g
  exact (show (∀ i>q.tap (level u), i≤q.source → q.stream s i=q.stream t i) ↔
    ∀ i>q.tap (level u), i≤q.source → q.stream t i=q.stream s i from
    ⟨fun f i m n => (f i m n).symm,fun f i m n => (f i m n).symm⟩).trans g

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads
