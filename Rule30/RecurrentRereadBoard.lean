import Rule30.RecurrentRereadResponse

/-!
Return of all the neighborhoods needed by the receiver gates. This
works on any row with a blank right end. In particular independent
writes in these neighborhoods are also retained at every checkpoint.
-/
namespace Rule30.Recurrent.Reread
open Append (Kind kind slotAt epoch period depth gap future panel fetch)

def offset (m i : Nat) : Int := 19*(epoch m i:Int)
def low (k : Kind) := slotAt k false

theorem low_range (k : Kind) : -5000 ≤ low k ∧ low k < 0 := by
  have := Append.slots k false
  unfold low
  omega

theorem wide (m : Nat) {i j : Nat} (lt : i < j) :
    offset m i + 20000 < offset m j := by
  have a : 525 ≤ Append.mult (kind m i) (kind m (i+1)) := by
    have := Append.ticks (kind m i)
    unfold Append.mult
    omega
  have b : 3 ≤ Append.quotient (epoch m i) := by
    have := Append.unit (epoch m i)
    omega
  have := Nat.mul_le_mul a b
  have d : epoch m (i+1) ≤ epoch m j := Append.distance m lt
  rw [Append.epoch,gap] at d
  unfold offset
  omega

theorem overlap {m i j : Nat} {z t : Int}
    (a : -5000 ≤ z) (b : z ≤ 5000) (c : -5000 ≤ t) (d : t ≤ 5000)
    (h : z-offset m i = t-offset m j) : i=j ∧ z=t := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := wide m lt;omega
  · subst j;omega
  · have := wide m gt;omega

theorem fixed {x : Row} (h : Line.Blank x) (k n : Nat) (z : Int)
    (lo : -5000-38*(k:Int) ≤ z) :
    Ruler.frame x (n*period k) z = x z := by
  have jump (j : Nat) :
      Ruler.frame x (j+period k) z = Ruler.frame x j z := by
    have q := Cascade.prefix_period x 863 (fun i hi => h i (by omega))
      (12*depth k) j (863-z) (by unfold depth;omega)
    unfold Cascade.frame at q
    unfold Ruler.frame period
    rwa [show 863+↑(j+2^(12*depth k))-(863-z) = z+↑(j+2^(12*depth k)) by omega,
      show 863+(j:Int)-(863-z)=z+j by omega] at q
  induction n with
  | zero => rw [Nat.zero_mul,Ruler.origin]
  | succ n ih => rw [Nat.succ_mul,jump,ih]

theorem persist {x : Row} (h : Line.Blank x) {i n : Nat} (le : i ≤ n) (m r : Nat)
    (j : Int) (lo : -5000 ≤ j) :
    fetch (future x m n r) m i j = fetch x m i j := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have a := Append.distance m (by omega : i ≤ n+r)
    rw [fetch,Append.future,Append.advanceRow,
      fixed (Append.future_blank h m n r) _ _ _ (by omega)]
    exact ih

theorem prior_region (ps : List Dual.Command) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    Region (fetch (panel ps a b n) ps.length i) (output ps a b i) := by
  obtain ⟨r,rfl⟩ : ∃ r, n=i+r := ⟨n-i,by omega⟩
  intro j lo _
  rw [← Append.ordinary,persist (Append.blank _ _ _ _) (Nat.le_refl _) _ _ _ lo,
    fetch,panel,Append.stamp,Append.frame_right]
  rfl

abbrev Mask := Nat → Bool
def none : Mask := fun _ => false

def atSite (m i : Nat) (p : Kind → Int) := p (kind m i)-offset m i

def changed (m n : Nat) (p : Kind → Int) (e : Mask) (j : Int) :=
  (List.range (n+1)).any (fun i => e i && decide (j = atSite m i p))

theorem changed_iff (m n : Nat) (p : Kind → Int) (e : Mask) (j : Int) :
    changed m n p e j = true ↔ ∃ i, i ≤ n ∧ e i = true ∧ j = atSite m i p := by
  simp [changed,List.any_eq_true,Nat.lt_succ_iff]

def write (x : Row) (m n : Nat) (p : Kind → Int) (e : Mask) : Row :=
  fun j => x j ^^ changed m n p e j

theorem unedited (x : Row) (m n : Nat) (p : Kind → Int) :
    write x m n p none = x := by
  funext j
  have h : changed m n p none j ≠ true := by simp [Ne,changed_iff,none]
  rw [write,Bool.eq_false_iff.mpr h,Bool.xor_false]

def Near (p : Kind → Int) := ∀ k, -5000 ≤ p k ∧ p k < 0

theorem low_near : Near low := low_range

theorem point_near : Near point := by
  intro k
  have := bounds k
  omega

theorem write_blank {x : Row} (h : Line.Blank x) (m n : Nat)
    {p : Kind → Int} (u : Near p) (e : Mask) :
    Line.Blank (write x m n p e) := by
  intro i hi
  have no : changed m n p e i ≠ true := by
    rw [Ne,changed_iff]
    rintro ⟨j,_,_,eq⟩
    have := u (kind m j)
    unfold atSite offset at eq
    omega
  rw [write,h _ hi,Bool.eq_false_iff.mpr no]
  rfl

theorem write_near (x : Row) (m n i : Nat) (le : i ≤ n)
    {p : Kind → Int} (u : Near p) (e : Mask) :
    Region (fetch (write x m n p e) m i)
      (Dual.mark (fetch x m i) (p (kind m i)) (e i)) := by
  intro j lo hi
  have eq : changed m n p e (j-offset m i) = (e i && decide (j = p (kind m i))) := by
    apply Bool.eq_iff_iff.mpr
    rw [changed_iff,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨v,_,h,t⟩
      have a := u (kind m v)
      obtain ⟨id,q⟩ := overlap (m:=m) (i:=i) (j:=v) (t:=p (kind m v))
        lo hi a.1 (by omega) t
      rwa [id,q,and_iff_left rfl]
    · rintro ⟨a,rfl⟩
      exact ⟨i,le,a,rfl⟩
  change (fetch x m i j ^^ changed m n p e (j-offset m i)) = _
  rw [eq]
  by_cases hit : j = p (kind m i) <;> cases d : e i <;> simp [Dual.mark,toggle,hit]

end Rule30.Recurrent.Reread
