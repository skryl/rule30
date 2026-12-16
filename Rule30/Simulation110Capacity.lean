import Rule30.Simulation110Loss
import Rule30.Front
import Rule30.Cascade
import Rule30.Plan.Packed

/-!
A necessary condition on one synchronized Rule 110 update. The physical
encoding of the input may depend on the entire logical row. At readout
the packet may shift either way and may reserve specified cells for
history. There is no condition on the final exterior.
-/
namespace Rule30.Simulation110

open ForwardLoom.Braid.Scan (step110)
open Plan.Packed (pack pack_bit pack_lt)

def Supported (n : Nat) (x : Row) : Prop :=
  ∀ i : Int, i < 0 ∨ (n:Int) ≤ i → x i = false

theorem Fits.support {n : Nat} {x : Row} (h : Fits n x) : Supported n x :=
  fun i z => h.1 i (by omega)

/-- A whole-line simulator must respect a collision on the whole line.
A clipped simulator drops the exterior of the logical output. -/
def Agrees (n : Nat) (clipped : Bool) (x y : Row) : Prop :=
  ∀ i : Int, clipped = false ∨ (0 ≤ i ∧ i < n) → step110 x i = step110 y i

theorem unpin_support {n k : Nat} (h : k < count (n+1)) : Supported n (unpin n k) := by
  intro i e
  exact (coalesces _ _ h).1 (i+1) (by omega)

theorem strip_support {n k : Nat} (h : k < count (n+3)) : Supported n (stripWords n k) := by
  rw [count] at h
  unfold stripWords
  split
  · exact unpin_support (by assumption)
  · exact (coalesces n _ (by omega)).support

/-- Only require equal successor rows to have a common representation
inside the returned packet, except at g specified sites. -/
structure Return (n t : Nat) (d : Int) (g : Nat) (sameOutput : Row → Row → Prop) where
  seed : Row → Row
  lo : Int
  hi : Int
  keep : Nat → Int
  distinctInputs : ∀ x y, Supported n x → Supported n y → seed x = seed y → x = y
  exterior : ∀ x y, Supported n x → Supported n y →
    ∀ i, i < lo ∨ hi ≤ i → seed x i = seed y i
  canonical : ∀ x y, Supported n x → Supported n y → sameOutput x y →
    ∀ i, lo+d ≤ i → i < hi+d → run (seed x) t i ≠ run (seed y) t i →
    ∃ k < g, keep k = i

variable {n t g : Nat} {d : Int} {sameOutput : Row → Row → Prop} {clipped : Bool}

def history (t : Nat) (d : Int) := ((t:Int)-d).natAbs

/-- The first g tests address reserved cells. The rest read the one
exposed end of the packet that travels at speed +1. -/
def Return.probe (p : Return n t d g sameOutput) (k : Nat) : Int :=
  if k < g then p.keep k
  else (if d ≤ (t:Int) then p.hi+d else p.lo+t) + ↑(k-g)

theorem Return.separates (p : Return n t d g sameOutput) {x y : Row}
    (a : Supported n x) (b : Supported n y) (ne : x ≠ y)
    (same : sameOutput x y) :
    ∃ k < g + history t d,
      run (p.seed x) t (p.probe k) ≠ run (p.seed y) t (p.probe k) := by
  have diff : p.seed x ≠ p.seed y := fun e => ne (p.distinctInputs _ _ a b e)
  obtain ⟨j,h⟩ := exists_rightmost (r:=p.hi) diff
    (fun i hi => p.exterior _ _ a b i (.inr (by omega)))
  have left : p.lo ≤ j := by
    apply Classical.byContradiction
    intro bad
    exact h.1 (p.exterior _ _ a b j (.inl (by omega)))
  have right : j < p.hi := by
    apply Classical.byContradiction
    intro bad
    exact h.1 (p.exterior _ _ a b j (.inr (by omega)))
  have live := (h.after t).1
  have probe : ∃ k < g + history t d, p.probe k = j + t := by
    unfold history
    by_cases inside : p.lo+d ≤ j+t ∧ j+t < p.hi+d
    · obtain ⟨k,l,e⟩ := p.canonical _ _ a b same _ inside.1 inside.2 live
      exact ⟨k,by omega,by rw [Return.probe,if_pos l,e]⟩
    by_cases drift : d ≤ (t:Int)
    · refine ⟨g + (j+t-(p.hi+d)).toNat,by omega,?_⟩
      rw [Return.probe,if_neg (by omega),if_pos drift]
      omega
    · refine ⟨g + (j-p.lo).toNat,by omega,?_⟩
      rw [Return.probe,if_neg (by omega),if_neg drift]
      omega
  obtain ⟨k,l,e⟩ := probe
  exact ⟨k,l,by rw [e];exact live⟩

/-- Every set of pairwise distinct inputs with one common successor consumes
at least as many different history strings. -/
theorem Return.family (p : Return n t d g sameOutput) (xs : Nat → Row) (size : Nat)
    (support : ∀ i < size, Supported n (xs i))
    (diff : ∀ i j, i < j → j < size → xs i ≠ xs j)
    (agree : ∀ i j, i < j → j < size → sameOutput (xs i) (xs j)) :
    size ≤ 2^(g + history t d) := by
  let h := g + history t d
  let bit := fun i k => run (p.seed (xs i)) t (p.probe k)
  obtain ⟨i,j,l,b,e⟩ := Cascade.duplicate (2^h) (fun i => pack (bit i) h)
    (fun i => pack_lt (bit i) h)
  apply Classical.byContradiction
  intro bad
  have hj : j < size := by unfold h at b;omega
  obtain ⟨k,lk,ne⟩ := p.separates (support i (by omega)) (support j hj)
    (diff i j l hj) (agree i j l hj)
  have eq := congrArg (fun a => Nat.testBit a k) e
  change (pack (bit i) h).testBit k = (pack (bit j) h).testBit k at eq
  rw [pack_bit,pack_bit,decide_eq_true (show k < h from lk),Bool.true_and,Bool.true_and] at eq
  exact ne eq

/-- Even requiring equality on the entire updated line loses at least
this many histories. Dropping the exterior can only increase the loss. -/
theorem Return.capacity (p : Return n t d g (Agrees n clipped)) : count (n+1) ≤ 2^(g + history t d) := by
  apply p.family (unpin n)
  · exact fun _ h => unpin_support h
  · exact fun _ _ l b => unpin_ne l b
  · intro i j l b x _
    rw [unpin_step (by omega),unpin_step b]

theorem Return.strip (p : Return n t d g (Agrees n true)) : count (n+3) ≤ 2^(g + history t d) := by
  apply p.family (stripWords n)
  · exact fun _ h => strip_support h
  · exact fun _ _ l b => strip_ne l b
  · intro i j l b x e
    have h : 0 ≤ x ∧ x < n := e.resolve_left (by decide)
    rw [strip_step (by omega) x h.1 h.2,strip_step b x h.1 h.2]

/-- At least two history bits per five logical cells, up to a constant.
The strip form has a smaller additive constant. -/
theorem Return.rate (p : Return n t d g (Agrees n clipped)) :
    2*n ≤ 5*(g + history t d) + 6 := by
  cases n with
  | zero => omega
  | succ m => exact capacityRate (m:=m) p.capacity

theorem Return.stripRate (p : Return n t d g (Agrees n true)) :
    2*n ≤ 5*(g + history t d) + 2 := by
  have h := capacityRate (m:=n+1) p.strip
  omega

theorem Return.causal (p : Return n t d g (Agrees n clipped))
    (speed : d.natAbs ≤ t) : 2*n ≤ 5*g + 10*t + 6 := by
  have h := p.rate
  unfold history at h
  omega

theorem noUniform (t : Nat) (d : Int) (g : Nat) (clipped : Bool) :
    ¬ ∀ n, Nonempty (Return n t d g (Agrees n clipped)) := by
  intro all
  obtain ⟨p⟩ := all (5*(g+history t d)+4)
  have := p.rate
  omega



/-- For the six-tick, four-sites-west timing of the three-cell strip,
no clean full-line return of this form covers all 27-bit inputs. -/
theorem Return.six (p : Return n 6 (-4) 0 (Agrees n clipped)) : n ≤ 26 := by
  have b : count (n+1) ≤ 1024 := p.capacity
  by_cases h : n ≤ 26
  · exact h
  have a := exceeds1024 (n-27)
  rw [show n-27+28=n+1 by omega] at a
  omega

/-- Dropping the two exterior tails of the updated logical row tightens
the clean-return limit to 24 cells. -/
theorem Return.sixStrip (p : Return n 6 (-4) 0 (Agrees n true)) : n ≤ 24 := by
  have b : count (n+3) ≤ 1024 := p.strip
  by_cases h : n ≤ 24
  · exact h
  have a := exceeds1024 (n-25)
  rw [show n-25+28=n+3 by omega] at a
  omega

end Rule30.Simulation110
