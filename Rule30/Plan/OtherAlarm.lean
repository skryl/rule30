import Rule30.Plan.Probe
import Rule30.Plan.Recurrence

/-!
Sharp widths for detectors that allow a pair to occur anywhere inside
a fixed window. The alarm still tests every physical tick. No analogous
bound for a single prescribed placement of 00, 01 or 10 is assumed.
-/
namespace Rule30.Plan.OtherAlarm
open ShortAlarm Recurrence

def pair (x : Row) (i : Int) (a b : Bool) := x i = a ∧ x (i+1) = b

/-- The oriented pair a,!a occurs somewhere in the four cells i through i+3. -/
def mixed (x : Row) (i : Int) (a : Bool) :=
  pair x i a (!a) ∨ pair x (i+1) a (!a) ∨ pair x (i+2) a (!a)

/-- Two zeros occur together somewhere in the three cells i through i+2. -/
def zeros (x : Row) (i : Int) :=
  pair x i false false ∨ pair x (i+1) false false

/-- Three consecutive quiet ticks force both inner sites low on the middle tick.
This is the entire finite calculation for both mixed-pair orientations. -/
theorem inner (x : Row) (i : Int) (a : Bool) :
    ¬mixed x i a → ¬mixed (step x) i a → ¬mixed (step (step x)) i a →
    pair (step x) (i+1) false false := by
  simp +arith only [mixed,pair,step,Int.sub_eq_add_neg,Int.add_assoc,Int.add_zero]
  generalize x (i + -2) = a₀, x (i + -1) = a₁, x i = a₂, x (i + 1) = a₃, x (i + 2) = a₄,
    x (i + 3) = a₅, x (i + 4) = a₆, x (i + 5) = a₇
  clear x i
  decide +revert +kernel

/-- A pair of ones immediately to the left of and including i forces
two adjacent zeros in the window now or one tick later. -/
theorem next_zeros (x : Row) (i : Int) :
    x (i-1) = true → x i = true → zeros x i ∨ zeros (step x) i := by
  simp +arith only [zeros,pair,step,Int.sub_eq_add_neg,Int.add_assoc,Int.add_zero]
  generalize x (i + -1) = a, x i = b, x (i+1) = c, x (i+2) = d, x (i+3) = e
  clear x i
  decide +revert +kernel

variable {x : Row} {i j : Int} {a : Bool}

/-- A quiet window makes a blank interval in the row on tick one. -/
theorem quiet (d : Nat) (silence : ∀ t ≤ d+2, ¬mixed (run x t) i a)
    (k : Int) (lo : i+1-d ≤ k) (hi : k ≤ i+2+d) : step x k = false := by
  apply blank d (i := i+1) _ k lo (by omega)
  intro t ht
  have z := inner (run x t) i a (silence t (by omega)) (silence (t+1) (by omega))
    (silence (t+1+1) (by omega))
  change pair (run x (t+1)) (i+1) false false at z
  rw [Nat.add_comm,run_add] at z
  exact z

private theorem predecessor (b c d e : Bool) :
    localRule b c d = false → localRule c d e = false → b = c := by
  decide +revert

/-- A single adjacent discrepancy anywhere forces both orientations
into every four-cell window within a distance-dependent deadline. -/
theorem from_change (h : x j ≠ x (j+1)) (i : Int) (a : Bool) :
    ∃ t ≤ (j-i).natAbs + 2, mixed (run x t) i a := by
  apply Classical.byContradiction
  intro absent
  have q := quiet (x := x) (i := i) (a := a) (j-i).natAbs
    (fun t ht miss => absent ⟨t,ht,miss⟩)
  apply h
  have h₁ := q (j+1) (by omega) (by omega)
  have h₂ := q (j+1+1) (by omega) (by omega)
  simp only [step,Int.add_sub_cancel] at h₁ h₂
  exact predecessor _ _ _ _ h₁ h₂

private theorem uniform (h : ∀ k, x k = x (k+1)) (t : Nat) (k : Int) :
    run x t k = run x t (k+1) := by
  induction t generalizing k with
  | zero => exact h k
  | succ t ih =>
    simp only [run,step]
    congr 1
    · simpa using ih (k-1)
    · exact ih k
    · exact ih (k+1)

/-- On arbitrary rows either oriented mixed-pair test succeeds exactly
when the initial row has an adjacent change. -/
theorem mixed_iff (x : Row) (i : Int) (a : Bool) :
    (∃ t, mixed (run x t) i a) ↔ ∃ j, x j ≠ x (j+1) := by
  constructor
  · rintro ⟨t,hit⟩
    apply Classical.byContradiction
    intro miss
    have same (k : Int) : x k = x (k+1) := Classical.byContradiction (fun h => miss ⟨k,h⟩)
    have impossible (k : Int) (h : pair (run x t) k a (!a)) : False := by
      have ne := uniform same t k
      rw [h.1,h.2] at ne
      cases a <;> contradiction
    rcases hit with g|g|g <;> exact impossible _ g
  · rintro ⟨j,h⟩
    obtain ⟨t,_,hit⟩ := from_change h i a
    exact ⟨t,hit⟩

/-- Arbitrarily late appearances need exactly the absence of global extinction.
In particular no left-tail hypothesis is required. -/
theorem mixed_returns (x : Row) (i : Int) (a : Bool) :
    (∀ s : Nat, ∃ t ≥ s, mixed (run x t) i a) ↔ Persists x := by
  constructor
  · intro late s
    obtain ⟨t,ht,hit⟩ := late s
    rw [← Nat.add_sub_of_le ht,run_add] at hit
    obtain ⟨j,h⟩ := (mixed_iff (run x s) i a).mp ⟨_,hit⟩
    cases c : run x s j with
    | true => exact ⟨j,c⟩
    | false => exact ⟨j+1,by cases d : run x s (j+1) <;> simp_all⟩
  · intro live s
    obtain ⟨j,h⟩ := live (s+1)
    have change : ∃ k, run x s k ≠ run x s (k+1) := by
      apply Classical.byContradiction
      intro none
      have same (k : Int) : run x s k = run x s (k+1) :=
        Classical.byContradiction (fun ne => none ⟨k,ne⟩)
      have left : run x s (j-1) = run x s j := by simpa using same (j-1)
      simp [run,step,left,← same j,localRule] at h
    obtain ⟨n,found⟩ := (mixed_iff (run x s) i a).mpr change
    exact ⟨s+n,by omega,by rwa [run_add]⟩

private theorem pinned (h : ¬FarPairs x) : ∃ k, Pinned.Held x k := by
  obtain ⟨r,no⟩ := Classical.not_forall.mp h
  have flip (k : Int) (le : k ≤ r) : x (k-1) = !x k := by
    have ne : x (k-1) ≠ x k := fun eq => no ⟨k-1,by omega,by simpa [EqualPair] using eq⟩
    cases a : x (k-1) <;> cases b : x k <;> simp_all
  cases b : x r with
  | true => exact ⟨r,Pinned.pin_of_alternating ⟨b,flip⟩⟩
  | false =>
    exact ⟨r-1,Pinned.pin_of_alternating
      ⟨by rw [flip r (by omega),b]; rfl,fun j hj => flip j (by omega)⟩⟩

private theorem no_zeros {k : Int} {n t : Nat} (held : Pinned.Held x k)
    (cover : i+1 < k+2*n) (late : 9*n ≤ t) : ¬zeros (run x t) i := by
  have pin : Pinned.Held (run x t) (k+2*n) := by
    rw [← Nat.add_sub_of_le late,run_add]
    exact (Pinned.spread held n).after _
  have unequal (j : Int) (lt : j < k+2*n) : ¬ pair (run x t) j false false := by
    intro h
    exact stripe (k+2*n-j).toNat (fun u _ => pin u) j (by omega) lt (h.1.trans h.2.symm)
  rintro (hit|hit)
  · exact unequal i (by omega) hit
  · exact unequal _ cover hit

/-- Two adjacent zeros recur within any three-cell window exactly when
the left tail is not eventually alternating. This includes extinction. -/
theorem zeros_returns (x : Row) (i : Int) :
    (∀ s : Nat, ∃ t ≥ s, zeros (run x t) i) ↔ FarPairs x := by
  constructor
  · intro returns
    apply Classical.byContradiction
    intro h
    obtain ⟨k,held⟩ := pinned h
    let n := (i+2-k).toNat
    obtain ⟨t,late,hit⟩ := returns (9*n)
    exact no_zeros held (by unfold n; omega) late hit
  · intro far s
    by_cases live : Persists x
    · obtain ⟨t,late,left,right⟩ := (returns_iff x (i-1)).mpr ⟨far,live⟩ s
      rw [Int.sub_add_cancel] at right
      rcases next_zeros _ _ left right with hit | hit
      · exact ⟨t,late,hit⟩
      · exact ⟨t+1,by omega,hit⟩
    · obtain ⟨t,empty⟩ := Classical.not_forall.mp live
      have off (j : Int) : run x t j = false := by
        cases h : run x t j with
        | true => exact False.elim (empty ⟨j,h⟩)
        | false => rfl
      exact ⟨t+s,by omega,by rw [run_add,fixed_zero empty]; exact .inl ⟨off _,off _⟩⟩

section Encoded
variable (e : Encoding) (w : List Bool)

private theorem near_change {j : Int} (diff : e.row w j ≠ e.row w (j+1)) :
    ∃ k, e.start w - e.left.bits.length - 1 ≤ k ∧
      k < e.start w + (e.data w).length + e.right.bits.length ∧
      e.row w k ≠ e.row w (k+1) := by
  by_cases left : j+1 < e.start w
  · let m := (e.start w - (j+1) - 1).toNat
    let r := m % e.left.bits.length
    have small : r < e.left.bits.length := Nat.mod_lt _ e.left.positive
    refine ⟨e.start w-2-r,by omega,by omega,?_⟩
    have read (u : Nat) : e.row w (e.start w-1-u) = e.left.read u := by
      rw [Encoding.row,if_pos (by omega),show (e.start w-(e.start w-1-u)-1).toNat=u by omega]
    rw [show j=e.start w-1-↑(m+1) by unfold m; omega,
        show e.start w-1-↑(m+1)+1=e.start w-1-m by omega,read,read] at diff
    rw [show e.start w-2-r+1=e.start w-1-r by omega,
        show e.start w-2-r=e.start w-1-↑(r+1) by omega,read,read]
    simpa [Period.read,r,Nat.mod_add_mod] using diff
  by_cases right : e.start w + (e.data w).length ≤ j
  · let m := (j-e.start w-(e.data w).length).toNat
    let r := m % e.right.bits.length
    have small : r < e.right.bits.length := Nat.mod_lt _ e.right.positive
    refine ⟨e.start w + (e.data w).length + r,by omega,by omega,?_⟩
    have read (u : Nat) : e.row w (e.start w+(e.data w).length+u) = e.right.read u := by
      rw [Encoding.row,if_neg (by omega),
        show (e.start w+(e.data w).length+u-e.start w).toNat=(e.data w).length+u by omega,
        dif_neg (by omega),Nat.add_sub_cancel_left]
    rw [show j=e.start w+(e.data w).length+m by unfold m; omega,
        show e.start w+(e.data w).length+m+1=e.start w+(e.data w).length+↑(m+1) by omega,
        read,read] at diff
    rw [show e.start w+(e.data w).length+r+1=e.start w+(e.data w).length+↑(r+1) by omega,
        read,read]
    simpa [Period.read,r,Nat.mod_add_mod] using diff
  exact ⟨j,by omega,by omega,diff⟩

theorem mixed_bound (i : Int) (a : Bool) :
    (∃ t, mixed (run (e.row w) t) i a) ↔
    ∃ t ≤ radius e w i + 1, mixed (run (e.row w) t) i a := by
  constructor
  · intro hit
    obtain ⟨j,diff⟩ := (mixed_iff _ _ _).mp hit
    obtain ⟨k,low,high,ne⟩ := near_change e w diff
    obtain ⟨t,bound,h⟩ := from_change ne i a
    exact ⟨t, by unfold radius; omega,h⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t,h⟩

theorem zeros_bound (i : Int) :
    (∃ t, zeros (run (e.row w) t) i) ↔
    ∃ t ≤ 21*radius e w (i-1)+1, zeros (run (e.row w) t) i := by
  constructor
  · intro hit
    by_cases bad : Broken e.left
    · by_cases live : ∃ k, e.row w k = true
      · obtain ⟨t,early,l,r⟩ := eleven e w (i-1) bad live
        rw [Int.sub_add_cancel] at r
        rcases next_zeros _ _ l r with h|h
        · exact ⟨t,by omega,h⟩
        · exact ⟨t+1,by omega,h⟩
      · obtain ⟨t,h⟩ := hit
        rw [fixed_zero live] at h
        exact ⟨0,by omega,h⟩
    · obtain ⟨k,lo,held⟩ := pin e w bad
      obtain ⟨t,h⟩ := hit
      have pos := e.left.positive
      have cov : i+1 < k+2*(radius e w (i-1):Int) := by unfold radius; omega
      have early : t < 9*radius e w (i-1) :=
        Nat.lt_of_not_le (fun late => no_zeros held cov late h)
      exact ⟨t,by omega,h⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t,h⟩
end Encoded

/-- A single two-cell cone at one spatial position, up to tick n. -/
def probe (x : Row) (i : Int) (a b : Bool) (n : Nat) :=
  Probe.within ⟨i,[a,b],by simp⟩ x n

private theorem probe_iff (x : Row) (i : Int) (a b : Bool) (n : Nat) :
    probe x i a b n = true ↔ ∃ t ≤ n, pair (run x t) i a b := by
  rw [probe,Probe.within_iff]
  have reads (y : Row) :
      Detector.fires ⟨i,[a,b],by simp⟩ y ↔ pair y i a b := by
    change (∀ j : Fin 2, y (i+j.val) = [a,b].get j) ↔ _
    rw [Fin.forall_fin_two]
    simp [pair]
  simp only [reads]

def checkMixed (e : Encoding) (w : List Bool) (i : Int) (a : Bool) :=
  let n := radius e w i + 1
  let test := fun j => probe (e.row w) j a (!a) n
  test i || test (i+1) || test (i+2)

def checkZeros (e : Encoding) (w : List Bool) (i : Int) :=
  let n := 21*radius e w (i-1)+1
  probe (e.row w) i false false n || probe (e.row w) (i+1) false false n

theorem checkMixed_correct (e : Encoding) (w : List Bool) (i : Int) (a : Bool) :
    checkMixed e w i a = true ↔ ∃ t, mixed (run (e.row w) t) i a := by
  rw [mixed_bound]
  simp only [checkMixed, Bool.or_eq_true, probe_iff, mixed, and_or_left, exists_or, or_assoc]

theorem checkZeros_correct (e : Encoding) (w : List Bool) (i : Int) :
    checkZeros e w i = true ↔ ∃ t, zeros (run (e.row w) t) i := by
  rw [zeros_bound]
  simp only [checkZeros, Bool.or_eq_true, probe_iff, zeros, and_or_left, exists_or]

/-- The 12-cell period 100111110000 in increasing site order. Each tick
advances the spatial phase by four, so only three rows ever appear. -/
def ring (i : Int) : Bool := (249 : Nat).testBit (i%12).toNat

private theorem ring_step (i : Int) : step ring i = ring (i+4) := by
  let r : Fin 12 := ⟨(i%12).toNat,by omega⟩
  have tab (j : Fin 12) : step ring j.val = ring ((j.val:Int)+4) := by decide +revert
  have e := tab r
  have m : (r.val:Int) = i%12 := by change ((i%12).toNat:Int) = _; omega
  simp only [step,ring] at e ⊢
  rw [show (i-1)%12=((r.val:Int)-1)%12 by omega,
      show (i+1)%12=((r.val:Int)+1)%12 by omega,
      show (i+4)%12=((r.val:Int)+4)%12 by omega,
      show i%12=(r.val:Int)%12 by omega]
  exact e

private def phase (n : Nat) : Row := fun j => ring (j+4*n)

private theorem ring_run (t : Nat) : run ring t = phase (t%3) := by
  have eq (n : Nat) : run ring n = phase n := by
    induction n with
    | zero => funext j; simp [run,phase]
    | succ n ih =>
      funext j
      rw [run,ih]
      have h := ring_step (j+4*n)
      simp only [step,phase] at h ⊢
      rw [show j-1+4*(n:Int) = j+4*n-1 by omega,
          show j+1+4*(n:Int) = j+4*n+1 by omega,
          show j+4*(↑(n+1):Int) = j+4*n+4 by omega,h]
  rw [eq]
  funext j
  simp only [phase,ring]
  rw [show (j+4*(t:Int))%12=(j+4*↑(t%3))%12 by omega]

/-- Smaller windows fail even on one fixed spatially periodic example.
At 0..2, 01 never occurs. At 1..3, 10 never occurs. At 3..4, 00 never
occurs. All three exceptions coexist on an active nonalternating orbit. -/
theorem sharp (t : Nat) :
    ¬pair (run ring t) 0 false true ∧ ¬pair (run ring t) 1 false true ∧
    ¬pair (run ring t) 1 true false ∧ ¬pair (run ring t) 2 true false ∧
    ¬pair (run ring t) 3 false false := by
  rw [ring_run]
  have table (j : Fin 3) :
      ¬pair (phase j.val) 0 false true ∧ ¬pair (phase j.val) 1 false true ∧
      ¬pair (phase j.val) 1 true false ∧ ¬pair (phase j.val) 2 true false ∧
      ¬pair (phase j.val) 3 false false := by
    unfold pair
    decide +revert
  exact table ⟨t%3,by omega⟩

theorem active : FarPairs ring ∧ Persists ring := by
  apply (returns_iff ring 3).mp
  intro s
  refine ⟨3*s,by omega,?_⟩
  rw [ring_run,show 3*s%3=0 by omega]
  decide

/-! Exact placements still open. The following obstruction does not
allow the alarm to slide within a wider interval. -/

/-- No detection at the single fixed pair i,i+1, including tick n. -/
def Quiet (x : Row) (i : Int) (a b : Bool) (n : Nat) :=
  ∀ t ≤ n, ¬pair (run x t) i a b

/-- For 00 and 01 the silent cut includes site i. For 10 it ends at i−1. -/
def cut (i : Int) (a : Bool) := if a then i-1 else i

/-- The left prefix closes under Rule 30 before an alarm. Avoiding 00
forces the OR input high. Avoiding 01 makes the OR equal its left input.
Two ticks of silence for 10 imply absence of 01 one position to the left. -/
theorem boundary (x : Row) (i : Int) (a b : Bool) (openPair : a && b = false) :
    ¬pair x i a b → ¬pair (step x) i a b →
    step x (cut i a) =
      (x (cut i a - 1) ^^ (if a || b then x (cut i a) else true)) := by
  cases a <;> cases b <;> try contradiction
  all_goals
    simp +arith only [cut,pair,step,Bool.false_or,Bool.true_or,if_true,
      Bool.false_eq_true,if_false,Int.sub_eq_add_neg,Int.add_assoc,Int.add_zero]
    generalize x (i + -2) = u, x (i + -1) = v, x i = w, x (i+1) = z, x (i+2) = r
    clear x i openPair
    decide +revert +kernel

/-- Two inputs agreeing on the initial prefix remain identical on it
throughout any common silent interval. This applies to arbitrary rows. -/
theorem silent_prefix {y : Row} {b : Bool} {n : Nat} (openPair : a && b = false)
    (same : ∀ j ≤ cut i a, x j = y j)
    (hx : Quiet x i a b n) (hy : Quiet y i a b n) :
    ∀ t ≤ n, ∀ j ≤ cut i a, run x t j = run y t j := by
  intro t
  induction t with
  | zero => exact fun _ => same
  | succ t ih =>
    intro bound j hj
    have le := Nat.le_of_succ_le bound
    by_cases eq : j = cut i a
    · subst j
      rw [run,run,boundary _ _ _ _ openPair (hx t le) (hx (t+1) bound),
        boundary _ _ _ _ openPair (hy t le) (hy (t+1) bound),
        ih le _ (by omega),ih le _ (by omega)]
    simp only [run,step,ih le (j-1) (by omega),ih le j hj,ih le (j+1) (by omega)]

private structure Block where
  c : Bool
  d : Bool
  e : Bool
  f : Bool

private def block (x : Row) (i : Int) : Block := ⟨x i,x (i+1),x (i+2),x (i+3)⟩

private def Block.next (z : Block) (l r : Bool) : Block :=
  ⟨localRule l z.c z.d,localRule z.c z.d z.e,
    localRule z.d z.e z.f,localRule z.e z.f r⟩

private theorem advance_block (x : Row) (i : Int) :
    block (step x) i = (block x i).next (x (i-1)) (x (i+4)) := by
  simp +arith only [block,Block.next,step,Int.sub_eq_add_neg,Int.add_assoc,Int.add_zero]

private def Block.code (z : Block) : Nat :=
  z.c.toNat + 2*z.d.toNat + 4*z.e.toNat + 8*z.f.toNat

/-- For two 4-cell windows with a shared left input and independent
right inputs, count the maximum number of consecutive quiet rows
beginning with different first pairs. The low nibble is entry (0,0).
The following kernel checks suffice regardless of how the table was found. -/
private def rank (z w : Block) : Nat :=
  (0x302030103020301300740044007600200000000000000002700250027003500040204010402050130054003400560020000000000000000140013001400130004020401040205013007400440076002000000000000000027002500270035000603060106030801300550035005800200000000000000001200120012001200 >>> (4*(z.code+16*w.code))) &&& 15

private def allowed (z : Block) : Prop := ¬(z.c = true ∧ z.d = false)

private theorem rank_bounds (z w : Block) (ok : allowed z) (ok' : allowed w) :
    rank z w ≤ 8 ∧ (rank z w = 0 ↔ z.c = w.c ∧ z.d = w.d) := by
  cases z; cases w
  unfold allowed at *
  decide +revert +kernel

private theorem decreases (z w : Block) (l r s : Bool)
    (p : 0 < rank z w) (ok : allowed (z.next l r)) (ok' : allowed (w.next l s)) :
    0 < rank (z.next l r) (w.next l s) ∧ rank (z.next l r) (w.next l s) < rank z w := by
  cases z; cases w
  unfold allowed at *
  decide +revert +kernel

/-- Eight common left inputs determine the pair itself if both traces
avoid 10 for those eight ticks and the following tick. -/
theorem sync (x y : Row) (i : Int)
    (same : ∀ k < 8, run x k (i-1) = run y k (i-1))
    (hx : Quiet x i true false 8) (hy : Quiet y i true false 8) :
    x i = y i ∧ x (i+1) = y (i+1) := by
  have b := rank_bounds (block x i) (block y i) (hx 0 (by decide)) (hy 0 (by decide))
  apply b.2.mp
  apply Nat.eq_zero_of_not_pos
  intro pos
  have bound (k : Nat) (hk : k ≤ 8) :
      let z := rank (block (run x k) i) (block (run y k) i)
      0 < z ∧ z+k ≤ 8 := by
    induction k with
    | zero => exact ⟨pos,b.1⟩
    | succ k ih =>
      obtain ⟨nz,le⟩ := ih (by omega)
      have ox : allowed (block (step (run x k)) i) := hx (k+1) hk
      have oy : allowed (block (step (run y k)) i) := hy (k+1) hk
      rw [advance_block] at ox oy
      rw [same k hk] at ox
      obtain ⟨p,d⟩ := decreases _ _ _ _ _ nz ox oy
      simp only [run,advance_block,same k hk]
      exact ⟨p,by omega⟩
  obtain ⟨p,q⟩ := bound 8 (by decide)
  omega

/-- Under the exact alarm 10, data to the right of i−1 cannot affect a
reader through i+1 until the final eight ticks of a silent interval. -/
theorem silent_ten {y : Row} {n : Nat} (same : ∀ j ≤ i-1, x j = y j)
    (hx : Quiet x i true false n) (hy : Quiet y i true false n)
    (t : Nat) (ht : t+8 ≤ n) (j : Int) (hj : j ≤ i+1) : run x t j = run y t j := by
  have frozen := silent_prefix (i := i) (a := true) (b := false) (by decide) same hx hy
  have edge (k : Nat) (hk : k < 8) :
      run (run x t) k (i-1) = run (run y t) k (i-1) := by
    rw [← run_add,← run_add]
    exact frozen _ (by omega) _ (by simp [cut])
  have later {z : Row} (h : Quiet z i true false n) : Quiet (run z t) i true false 8 := by
    intro k hk
    rw [← run_add]
    exact h _ (by omega)
  have pair_eq := sync _ _ i edge (later hx) (later hy)
  rcases show j ≤ i-1 ∨ j=i ∨ j=i+1 by omega with left|rfl|rfl
  · exact frozen _ (by omega) _ left
  · exact pair_eq.1
  · exact pair_eq.2

private def exampleRow (b : Bool) : Row := fun j =>
  if j < 0 then decide (j = -7 ∨ j = -2 ∨ j = -1)
  else if b then decide (j = 0 ∨ j = 1) else decide (j = 1 ∨ j = 5)

/-- The eight-tick margin is sharp. Both finite patches are quiet at sites
0 and 1 through tick seven despite disagreeing at site zero initially. -/
theorem eight_needed :
    ∃ x y : Row, (∀ j ≤ -1, x j = y j) ∧ x 0 ≠ y 0 ∧
      Quiet x 0 true false 7 ∧ Quiet y 0 true false 7 ∧ pair (run x 8) 0 true false := by
  have early (b : Bool) (t : Fin 8) : ¬pair (run (exampleRow b) t.val) 0 true false := by
    unfold pair
    decide +revert +kernel
  refine ⟨exampleRow false,exampleRow true,?_,by decide,
    fun t ht => early false ⟨t,by omega⟩,fun t ht => early true ⟨t,by omega⟩,?_⟩
  · intro j hj
    simp [exampleRow,show j < 0 by omega]
  · unfold pair
    decide +kernel

end Rule30.Plan.OtherAlarm
