import Rule30.CompassQueueMarked

/-!
Read below the fixed source on two rows simultaneously. Stop at
the first 1 on either row. Accept exactly when this 1 belongs to the
old row alone. Both heads move left together. No address is supplied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Echo
open CTS (Program)
open Pulse (Word)

abbrev Trace := Nat → Row

inductive Scan (x y : Row) : Int → Bool → Prop
  | earlier {i} : y i=true → Scan x y i false
  | later {i} : x i=true → y i=false → Scan x y i true
  | left {i b} : x i=false → y i=false → Scan x y (i-1) b → Scan x y i b

def compareAt (L : Trace) (s t : Nat) (b : Bool) := Scan (L s) (L t) (-3) b

variable {x y : Row} {b c : Bool} {i : Int}

theorem Scan.unique (h : Scan x y i b) (g : Scan x y i c) : b=c := by
  induction h generalizing c with
  | earlier h => cases g <;> simp_all
  | later u v => cases g <;> simp_all
  | left u v h ih =>
    cases g with
    | earlier z => simp_all
    | later z => simp_all
    | left _ _ z => exact ih z

private theorem zeros {k : Int} (h : k≤i) (z : ∀ l, k<l → l≤i → x l=false ∧ y l=false)
    (hit : Scan x y k b) : Scan x y i b := by
  induction n : (i-k).toNat generalizing i with
  | zero =>
    rw [show i=k by omega]
    exact hit
  | succ n ih =>
    obtain ⟨a,d⟩ := z i (by omega) (Int.le_refl _)
    exact .left a d (ih (by omega) (fun l u v => z l u (by omega)) (by omega))

variable {p : Program} {j k s t : Nat} {w : Word} {L : Trace}

theorem order (h : (panel p).touch x j) (g : (panel p).touch y k) :
    Scan x y (-3) (decide (j<k)) := by
  let q := panel p
  have src : q.source= -2 := rfl
  have hx := ((q.blank ..).mp h.1).2
  have hy := ((q.blank ..).mp g.1).2
  have gj := q.geometry j
  have gk := q.geometry k
  by_cases e : j<k
  · have u : q.tap k<q.tap j := q.decreasing e
    rw [decide_eq_true e]
    apply zeros (k:=q.tap j) (by omega)
    · exact fun l a d => ⟨hx _ a (by omega),hy _ (by omega) (by omega)⟩
    exact .later h.2 (hy _ u (by omega))
  have u : q.tap j≤q.tap k := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt e) with v|v
    · rw [v];exact Int.le_refl _
    exact Int.le_of_lt (q.decreasing v)
  rw [decide_eq_false e]
  apply zeros (k:=q.tap k) (by omega)
  · exact fun l a d => ⟨hx _ (by omega) (by omega),hy _ a (by omega)⟩
  exact .earlier g.2

/-- The only link from the observer's time coordinates to the proof's
stream indices. It is a property of a launch, not an observer query. -/
def Launch (p : Program) (L : Trace) (s j : Nat) (w : Word) :=
  ∀ t, L (s+t)=(panel p).stream (launch j w+t)

theorem Launch.here (h : Launch p L s j w) : L s=install p j w := by
  simpa only [Nat.add_zero] using h 0

theorem Launch.move {r : Nat} {v : Word} (h : Launch p L s j w)
    (e : launch j w+r=launch k v) : Launch p L (s+r) k v := by
  intro t
  rw [Nat.add_assoc,h,←Nat.add_assoc,e]

theorem Launch.scan (h : Launch p L s j w) (t : Nat) :
    compareAt L s (s+t) (decide (2^(j+1) ∣ launch j w+t)) := by
  let q := panel p
  obtain ⟨i,m,a⟩ := Ruler.decompose (launch j w+t) (Nat.add_pos_left (range ..).1 t)
  have tag : q.touch (L (s+t)) i := by
    rw [h,a]
    exact q.tagged ..
  have u : q.touch (L s) j := by
    rw [h.here]
    exact q.touched ..
  have eq : 2^(j+1) ∣ launch j w+t ↔ j<i := by
    rw [a]
    constructor
    · intro d
      apply Classical.byContradiction
      intro z
      have d' : 2^i*2 ∣ 2^i*(2*m+1) := by
        rw [← Nat.pow_succ]
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) d
      have e := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos i) d'
      omega
    exact fun g => Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 g) _
  simpa only [compareAt,eq] using order u tag

end Rule30.Rotor.Front.Pair.Compass.Queue.Echo
