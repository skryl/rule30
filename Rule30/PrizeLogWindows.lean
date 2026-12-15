import Rule30.PrizeTapPhases

/-!
Logarithmic savings in both center windows.

Choose a delay p and a known lower bound B on the tap position. If
the tap lies within B+4p+5 cells of the edge, use it directly. If it
lies farther away, the prefix of that length repeats by (B+4p+5)p.
At every later time its last 2p+4 bits contain both a high and an
equal pair. This replaces the tap with a marker whose position can
vary with the row. In either case the saving depends on B.

The reset argument and the obstruction to long settled alternation
are related to Rule30Open.Diagonals.SettledSlope in lhallee/rule30-open.
The proof here assumes no linear bound on settling times. It uses
a single delay for each scale, together with a dichotomy on its tap.
-/

namespace Rule30.Prize.LogWindows
open Clock Carrier Center TapWindows

variable {x : Row} {p t s k j B n : Nat} {i : Int}

/-- If a common return of the prefix eventually extends by one bit,
it already extends after waiting one period. The one-bit return map
is either fixed after that wait or continues to flip forever. -/
private theorem reset (h : Returns x i t p) (pos : 0 < p)
    (settles : Returns x (i+1) s p) : Returns x (i+1) (t+p) p := by
  apply (h.later (Nat.le_add_right _ _)).extend
  apply Classical.byContradiction
  intro flip
  have ne : ray x (t+p) (i+1) ≠ ray x t (i+1) :=
    fun same => flip ((h.extend same).later (Nat.le_add_right _ _) _ (Int.le_refl _))
  have twice : Returns x (i+1) t (p+p) := by
    apply Returns.extend
    · simpa [Nat.mul_two] using h.times 2
    · rw [← Nat.add_assoc]
      rw [Bool.eq_not_of_ne flip, Bool.eq_not_of_ne ne, Bool.not_not]
  have late : s ≤ t+(p+p)*s := by
    have := Nat.mul_le_mul_right s (show 1 ≤ p+p by omega)
    omega
  have same := settles.later late _ (Int.le_refl _)
  rw [show t+(p+p)*s+p = t+p+(p+p)*s by omega,
    ((twice.later (Nat.le_add_right _ p)).times s) _ (Int.le_refl _),
    (twice.times s) _ (Int.le_refl _)] at same
  exact ne same

/-- Use the eventual location k of a tap to certify period p
through a shorter prefix by j*p ticks, independent of k. -/
theorem early_return (root : Root x) (pos : 0 < p) (a : Tap x p k) (lt : j < k) :
    Returns x j (j*p) p := by
  induction j with
  | zero => exact root.initial _
  | succ j ih =>
    rw [Nat.succ_mul, Int.natCast_succ]
    exact reset (ih (by omega)) pos (a.prior.narrow (by omega))

/-- Two traces at distance two cannot agree at a pair of adjacent
moving sites for all future times. Left permutivity would propagate
both agreements backwards in space past the leading one. -/
private theorem no_pair (root : Root x) (i : Nat)
    (rep : ∀ u : Nat, ray x (t+u) i = ray x (t+u) (i+2) ∧
      ray x (t+u) (i+1) = ray x (t+u) (i+3)) : False := by
  have back (r u : Nat) :
      ray x (t+u) (↑i-r) = ray x (t+u) (↑i-r+2) ∧
      ray x (t+u) (↑i-r+1) = ray x (t+u) (↑i-r+3) := by
    induction r generalizing u with
    | zero => simpa using rep u
    | succ r ih =>
      have next := (ih (u+1)).2
      rw [← Nat.add_assoc, advance, advance,
        show (↑i:Int)-r+1-2 = ↑i-↑(r+1) by omega,
        show (↑i:Int)-r+3-2 = ↑i-↑(r+1)+2 by omega,
        Int.add_sub_cancel, show (↑i:Int)-r+3-1 = ↑i-r+2 by omega,
        (ih u).1,(ih u).2, localRule, localRule,Bool.xor_left_inj] at next
      refine ⟨next,?_⟩
      rw [show (↑i:Int)-↑(r+1)+1 = ↑i-r by omega,
        show (↑i:Int)-↑(r+1)+3 = ↑i-r+2 by omega, (ih u).1]
  have impossible := (back (i+2) 0).1
  rw [(root.after _).blank _ (by omega), show (↑i:Int)-↑(i+2)+2 = 0 by omega,
    (root.after _).high] at impossible
  contradiction

/-- A period-p prefix cannot contain 2p+4 consecutive cells with
spatial period two at any settled time. This treats constant and
alternating strips at the same time. -/
theorem irregular (root : Root x) (pos : 0 < p)
    (h : Returns x (↑(j+2*p+3:Nat)) t p) :
    ∃ z : Int, j ≤ z ∧ z+2 ≤ (↑(j+2*p+3:Nat)) ∧ ray x t z ≠ ray x t (z+2) := by
  apply Classical.byContradiction
  intro none
  have grows (u : Nat) (i : Int) (lo : j+2*↑u ≤ i) (hi : i+2 ≤ (↑(j+2*p+3:Nat))) :
      ray x (t+u) i = ray x (t+u) (i+2) := by
    induction u generalizing i with
    | zero =>
      exact Classical.byContradiction (fun ne => none ⟨i,by omega,hi,ne⟩)
    | succ u ih =>
      rw [← Nat.add_assoc, advance, advance,
        ih (i-2) (by omega) (by omega), ih (i-1) (by omega) (by omega),
        ih i (by omega) hi, show i-2+2=i+2-2 by omega, show i-1+2=i+2-1 by omega]
  have shift (u : Nat) (i : Int) (lo : j+2*↑p ≤ i) (hi : i+2 ≤ (↑(j+2*p+3:Nat))) :
      ray x (t+u) i = ray x (t+u) (i+2) := by
    have mod := Nat.mod_lt u pos
    have phase := (h.later (Nat.le_add_right t (u%p))).times (u/p)
    unfold Returns at phase
    rw [Nat.add_assoc t, Nat.mod_add_div] at phase
    rw [phase _ (by omega), phase _ hi]
    exact grows _ _ (by omega) hi
  apply no_pair (t:=t) root (j+2*p)
  intro u
  refine ⟨shift u _ (by omega) (by omega), ?_⟩
  rw [show (↑(j+2*p:Nat):Int)+3 = ↑(j+2*p:Nat)+1+2 by omega]
  exact shift u _ (by omega) (by omega)

private theorem pair (root : Root x) (pos : 0 < p)
    (h : Returns x (↑(j+2*p+3:Nat)) t p) :
    ∃ z : Int, j ≤ z ∧ z+1 ≤ (↑(j+2*p+3:Nat)) ∧ ray x t z = ray x t (z+1) := by
  obtain ⟨z,lo,hi,ne⟩ := irregular root pos h
  by_cases same : ray x t z = ray x t (z+1)
  · exact ⟨z,lo,by omega,same⟩
  refine ⟨z+1,by omega,by omega,?_⟩
  rw [show z+1+1=z+2 by omega]
  exact (Bool.eq_not_of_ne (Ne.symm same)).trans (Bool.eq_not_of_ne (Ne.symm ne)).symm

private theorem high (root : Root x) (pos : 0 < p)
    (h : Returns x (↑(j+2*p+3:Nat)) t p) :
    ∃ z : Int, j ≤ z ∧ z ≤ (↑(j+2*p+3:Nat)) ∧ ray x t z = true := by
  obtain ⟨z,lo,hi,ne⟩ := irregular root pos h
  cases bit : ray x t z with
  | true => exact ⟨z,lo,by omega,bit⟩
  | false => exact ⟨z+2,by omega,hi, by rw [Bool.eq_not_of_ne (Ne.symm ne),bit];rfl⟩

private theorem low_wait (root : Root x) (pos : 0 < p)
    (rep : Returns x (↑(j+2*p+3:Nat)) t p) (atJ : B+2*p+2 = j)
    (late : 5*t ≤ 4*s+B) (room : j+2*p+3 < s) (i : Nat) (small : i ≤ 1) :
    ∃ d : Nat, 5*d ≤ 3*(s+i-B)+15 ∧ run x (s+d) i = false := by
  let m := (s+i-(j+2*p+3))/5
  let d := s+i-j-2*m
  have earlier : t ≤ s-m := by unfold m;omega
  obtain ⟨z,lo,hi,equal⟩ := pair root pos (rep.later earlier)
  unfold ray at equal
  rw [show z+1-↑(s-m)=z-↑(s-m)+1 by omega] at equal
  apply Classical.byContradiction
  intro none
  apply Windows.pair_limit (s:=s) (k:=m) (d:=d) (i:=i) equal _
    (by unfold m;omega) (by unfold d m;omega) (by unfold m;omega)
  intro u hu
  cases bit : run x (s+u) i with
  | true => rfl
  | false => exact False.elim (none ⟨u,by unfold d m at *;omega,bit⟩)

private theorem high_wait (root : Root x) (pos : 0 < p)
    (rep : Returns x (↑(j+2*p+3:Nat)) t p) (atJ : B+2*p+2 = j)
    (late : 5*t ≤ 4*s+B) (room : j+2*p+3 < s) :
    ∃ d : Nat, 5*d ≤ 11*(s-B)+10 ∧ run x (s+d) 0 = true := by
  obtain ⟨z,lo,hi,on⟩ := high root pos (rep.later (show t ≤ s by omega))
  apply Classical.byContradiction
  intro none
  have low (u : Nat) (hl : s ≤ u) (hr : 5*(u-s) ≤ 11*(s-B)+10) : run x u 0 = false := by
    cases bit : run x u 0 with
    | false => rfl
    | true => exact False.elim (none ⟨u-s,hr,by rwa [Nat.add_sub_of_le hl]⟩)
  let a := s+(s-B-1)
  have rise : run x a 1 = true := by
    cases bit : run x a 1 with
    | true => rfl
    | false =>
      have blank (u : Nat) (hu : u ≤ s-B-1) :
          run (run x s) u 0 = false ∧ run (run x s) u (0+1) = false := by
        rw [← run_add]
        refine ⟨low _ (by omega) (by omega), ?_⟩
        cases val : run x (s+u) (0+1) with
        | false => rfl
        | true =>
          have bad := stays val (show s+u ≤ a by unfold a; omega)
            (fun v l r => low v (by omega) (by unfold a at *;omega))
          exact False.elim (Bool.false_ne_true (bit.symm.trans bad))
      have off := Plan.ShortAlarm.blank (s-B-1) blank (z-s) (by omega) (by omega)
      exact False.elim (Bool.false_ne_true (off.symm.trans on))
  obtain ⟨d,dl,off⟩ := low_wait (s:=a) root pos rep atJ
    (by unfold a;omega) (by unfold a;omega) 1 (by decide)
  have bad := stays (i:=0) rise (show a ≤ a+d by omega)
    (fun v l r => low v (by unfold a at *;omega) (by unfold a at *;omega))
  exact Bool.false_ne_true (off.symm.trans bad)

/-- Whichever side of the cutoff contains the first flip, the
waiting-time saving is controlled by a lower bound B on its position.
The hypothesis uses no upper bound on the tap position. -/
theorem from_depth (root : Root x) (pos : 0 < p) (tap : Tap x p k)
    (deep : B ≤ k) (late : 5*((B+4*p+5)*p+1) ≤ 4*s+B) (v : Bool) :
    ∃ d : Nat, 5*d ≤ (if v then 11*(s-B)+10 else 3*(s-B)+15) ∧
      run x (s+d) 0 = v := by
  let j := B+2*p+2
  let K := B+4*p+5
  have width : j+2*p+3 = K := by unfold j K; omega
  change 5*(K*p+1) ≤ 4*s+B at late
  have size : K ≤ K*p := by have := Nat.mul_le_mul_left K pos; omega
  have room : j+2*p+3 < s := by unfold j at *;omega
  by_cases near : k ≤ K
  · have liveBy : 5*(live p k) ≤ 4*s+B := by
      have positive := tap.pos
      rw [live,← Nat.succ_mul, show (k-1).succ=k by omega]
      have := Nat.mul_le_mul_right p near
      omega
    obtain ⟨d,dl,bit⟩ := window (q:=s-k) (s:=s) (i:=0) tap
      (by omega) (by omega) (by omega) v
    refine ⟨d,?_,bit⟩
    cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
  have rep := early_return root pos tap (show j+2*p+3 < k by omega)
  have early : 5*((j+2*p+3)*p) ≤ 4*s+B := by rw [width];omega
  cases v with
  | true => exact high_wait root pos rep (show B+2*p+2=j from rfl) early room
  | false => exact low_wait root pos rep (show B+2*p+2=j from rfl) early room 0 (by decide)

/-- The 16-cycle prefix and the separation of later taps supply a
uniform lower bound on depth. Each quadrupling of the start time
guarantees another 21 sites of saving in the distance estimate. -/
theorem geometric (root : Root x) (n : Nat) (late : 1065540*4^n ≤ s) (v : Bool) :
    ∃ t ≥ s, 5*t + (if v then 585278+231*n else 159609+63*n) ≤
      (if v then 16 else 8)*s ∧ run x t 0 = v := by
  let B := 53208+21*n
  let p := 2^(n+4)
  have hp : 0 < p := Nat.two_pow_pos _
  have base (r : Nat) : 53213+21*r ≤ 53213*2^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [Nat.pow_succ];omega
  have cap : B+4*p+5 ≤ 53277*2^n := by
    have := base n
    unfold B p
    rw [Nat.pow_add]
    omega
  have size : (B+4*p+5)*p ≤ 852432*4^n := calc
    _ ≤ (53277*2^n)*(16*2^n) := Nat.mul_le_mul cap (by unfold p;rw [Nat.pow_add];omega)
    _ = (53277*16)*(2^n*2^n) := Nat.mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [← Nat.mul_pow]
  have ready : 5*((B+4*p+5)*p+1) ≤ 4*s+B := by unfold B at *;omega
  have room := Nat.mul_le_mul_left (B+4*p+5) hp
  obtain ⟨k,tap⟩ := root.clocks hp
  obtain ⟨d,dl,hit⟩ := from_depth root hp tap (TapPhases.depth root n tap) ready v
  refine ⟨s+d,by omega,?_,hit⟩
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> unfold B at * <;> omega

/-- The improvement over the geometric center deadlines grows at
least logarithmically, for both colors and every rooted seed. -/
theorem logarithmic (root : Root x) (late : 1065540 ≤ s) (v : Bool) :
    let n := (s/1065540).log2/2
    ∃ t ≥ s, 5*t + (if v then 585278+231*n else 159609+63*n) ≤
      (if v then 16 else 8)*s ∧ run x t 0 = v := by
  apply geometric root
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide), show (4:Nat) = 2^2 by decide,
    ← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.log2_self_le (show s/1065540 ≠ 0 by omega))

end Rule30.Prize.LogWindows
