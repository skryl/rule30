import Rule30.Center
import Rule30.Edges

/-!
Finite certificates for the center of a single black cell (time zero included).
A homogeneous binary recurrence has to survive XOR of shifts. A deterministic
sequential generator has to repeat its entire future when its state repeats.
These restrictions give different bounds. Neither counts operations performed
by a general algorithm given the time index in binary.
-/

namespace Rule30.PrizeLinear
open Plan.Packed

def center (t : Nat) := run Counter.one t 0

/-- A list of offsets denotes the XOR of the indicated translates. -/
def taps (x : Nat → Bool) : List Nat → Nat → Bool
  | [], _ => false
  | i :: w, k => x (k+i) ^^ taps x w k

/-- A fixed list of taps predicts each output of index d through N-1.
The empty list predicts zero. Repeated offsets cancel in pairs. -/
def LinearOn (x : Nat → Bool) (N d : Nat) (a : List Nat) :=
  (∀ i ∈ a, i < d) ∧ ∀ k, k+d < N → x (k+d) = taps x a k

variable {x y : Nat → Bool} {w a : List Nat} {N d k r : Nat}

private theorem silent (h : ∀ i ∈ w, x (k+i) = false) : taps x w k = false := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [taps, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    rfl

private theorem split (x y : Nat → Bool) (a : List Nat) (k : Nat) :
    taps (fun t => x t ^^ y t) a k = (taps x a k ^^ taps y a k) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [taps, taps, taps, ih]
    exact (show ∀ b c d e : Bool, ((b ^^ c) ^^ (d ^^ e)) = ((b ^^ d) ^^ (c ^^ e))
      by decide) _ _ _ _

private theorem shift (x : Nat → Bool) (i : Nat) (a : List Nat) (k : Nat) :
    taps (fun t => x (t+i)) a k = taps x a (k+i) := by
  induction a with
  | nil => rfl
  | cons j a ih => rw [taps, taps, ih, show k+j+i = k+i+j by omega]

theorem LinearOn.combine (h : LinearOn x N d a) (fits : ∀ i ∈ w, k+d+i < N) :
    taps x w (k+d) = taps (taps x w) a k := by
  induction w with
  | nil => exact (silent (fun _ _ => rfl)).symm
  | cons i w ih =>
    have hi := fits i (by simp)
    change (x (k+d+i) ^^ taps x w (k+d)) =
      taps (fun t => x (t+i) ^^ taps x w t) a k
    rw [split (fun t => x (t+i)), shift, show k+d+i = k+i+d by omega,
      h.2 _ (by omega), ih (fun j hj => fits j (by simp [hj]))]

/-- A delayed first one of any XOR of shifts obstructs short recurrences. -/
theorem LinearOn.bound (h : LinearOn x N d a) (fits : ∀ i ∈ w, r+i < N)
    (zero : ∀ k < r, taps x w k = false) (one : taps x w r = true) : r < d := by
  apply Classical.byContradiction
  intro le
  have eq := h.combine (k := r-d) (w := w) (fun i hi => by
    have := fits i hi
    omega)
  rw [show r-d+d = r by omega, one, silent (fun i hi => zero _ (by
    have := h.1 i hi
    omega))] at eq
  contradiction

/-- Pack center outputs in increasing order from the low bit. -/
def history (N : Nat) := pack (fun t => Counter.read t t) N

theorem history_bit (h : k < N) : (history N).testBit k = center k := by
  simp [history, pack_bit, h, Counter.read_eq, Carrier.ray, center]

def mix (v : Nat) : List Nat → Nat
  | [] => 0
  | i :: w => (v >>> i) ^^^ mix v w

private theorem mix_bit (fits : ∀ i ∈ w, k+i < N) :
    (mix (history N) w).testBit k = taps center w k := by
  induction w with
  | nil => simp [mix, taps]
  | cons i w ih =>
    rw [mix, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm i k,
      history_bit (fits i (by simp)), ih (fun j hj => fits j (by simp [hj])), taps]

def offsets (mask width : Nat) : List Nat :=
  (List.range width).filter (fun i => mask.testBit i)

/-- Check all first r+1 parities at once using packed shifts. -/
theorem check_linear {mask width : Nat} (h : LinearOn center N d a)
    (fits : r + width ≤ N)
    (check : (mix (history N) (offsets mask width) &&& ones (r+1)) = 2^r) : r < d := by
  have within (i) (hi : i ∈ offsets mask width) : r+i < N := by
    have lt := List.mem_range.mp (List.mem_filter.mp hi).1
    omega
  have bit (j) (le : j ≤ r) : taps center (offsets mask width) j = decide (r = j) := by
    have eq := congrArg (fun v => Nat.testBit v j) check
    have valid : ∀ i ∈ offsets mask width, j+i < N := fun i hi => by
      have := within i hi
      omega
    simpa [Nat.testBit_and, ones_bit, show j < r+1 by omega, mix_bit valid,
      Nat.testBit_two_pow] using eq
  exact h.bound within (fun j hj => by simp [bit j (by omega), show r ≠ j by omega])
    (by simp [bit r (Nat.le_refl _)])

/-- The first 1,024 center bits require order at least 513. -/
theorem center_linear (h : LinearOn center 1024 d a) : 513 ≤ d := by
  apply check_linear (r := 512) (width := 506)
    (mask := 0x34578b409db92c8e3568feab6685cf1068243c7727cbb7a3740e7705488d0a267539dbdacaf3695e67a9c454d94b64839d82a35aecc95462041dea70a49c1b7)
    h (by decide)
  decide +kernel

/-- Check the matching upper bound, with tap i multiplying bit k+i. -/
theorem check_fit {mask : Nat} (check :
    (mix (history N) (offsets mask d) &&& ones (N-d)) = history N >>> d) :
    LinearOn center N d (offsets mask d) := by
  have lt (i) (hi : i ∈ offsets mask d) : i < d := List.mem_range.mp (List.mem_filter.mp hi).1
  refine ⟨lt,?_⟩
  intro j hj
  have fits : ∀ i ∈ offsets mask d, j+i < N := fun i hi => by
    have := lt i hi
    omega
  have eq := congrArg (fun v => Nat.testBit v j) check.symm
  simpa [Nat.testBit_and, ones_bit, show j < N-d by omega, mix_bit fits,
    Nat.testBit_shiftRight, Nat.add_comm d j, history_bit hj] using eq

/-- An order-513 recurrence suffices on this prefix. -/
theorem center_linear_fit : ∃ a, LinearOn center 1024 513 a := by
  refine ⟨_, check_fit
    (mask := 0x151333608b1e93dc641da28a0c71ac7e3a82404476ef9d85cc81a0a763de43360e19523f47ea4cb59d46e2e18c4a2b6e04edd34336cbd4f131b5548908c1672c)
    ?_⟩
  decide +kernel

/-- The sequence has a repeated future by state count M. This is the
pigeonhole property of deterministic sequential generators. -/
def RepeatsBy {α : Type} (f : Nat → α) (M : Nat) :=
  ∃ i j, i < j ∧ j ≤ M ∧ ∀ k, f (i+k) = f (j+k)

/-- A width-w block first occurs at time r. -/
def Fresh {α : Type} (f : Nat → α) (r w : Nat) :=
  ∀ i < r, ∃ k < w, f (i+k) ≠ f (r+k)

variable {α : Type} {m M : Nat} {f g : Nat → α}

/-- A time-homogeneous m-state machine gives a repeat by m. -/
theorem machine (s : Nat → Fin m) (next : Fin m → Fin m)
    (step : ∀ t, s (t+1) = next (s t)) (out : Fin m → α) :
    RepeatsBy (fun t => out (s t)) m := by
  obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate m (fun t => (s t).val) (fun t => (s t).isLt)
  refine ⟨i,j,lt,le,fun k => congrArg out ?_⟩
  induction k with
  | zero => exact Fin.ext eq
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, step, step, ih]

/-- Reuse the two-front observer theorem. The state count includes its
packed outward views. No external time counter is supplied. -/
theorem edge_machine (e : Encoding) (w : List Bool) (a b : Int)
    (o : Edges.Observer m) (out : Fin m × Edges.View → α) :
    RepeatsBy (fun t => out (Edges.state e w a b o t)) (2^Edges.span e w a b * m) := by
  obtain ⟨i,j,lt,le,rep⟩ := Edges.repeats e w a b o
  exact ⟨i,j,lt,le,fun k => congrArg out (rep k)⟩

theorem Fresh.bound {width : Nat} (first : Fresh g r width)
    (rep : RepeatsBy f M) (fits : r+width ≤ N) (correct : ∀ t < N, f t = g t) :
    r < M := by
  obtain ⟨i,j,lt,le,eq⟩ := rep
  apply Classical.byContradiction
  intro small
  obtain ⟨k,hk,ne⟩ := first (i+(r-j)) (by omega)
  have same := eq (r-j+k)
  rw [correct _ (by omega), correct _ (by omega), ← Nat.add_assoc,
    show j+(r-j+k) = r+k by omega] at same
  exact ne same

/-- Check uniqueness of the suffix by comparing packed substrings. -/
theorem check_fresh {width : Nat} (fits : r+width ≤ N)
    (check : ((List.range r).all fun j =>
      ((history N >>> j) &&& ones width) != ((history N >>> r) &&& ones width)) = true) :
    Fresh center r width := by
  intro i hi
  have diff := List.all_eq_true.mp check i (List.mem_range.mpr hi)
  apply Classical.byContradiction
  intro same
  have eq : ((history N >>> i) &&& ones width) = ((history N >>> r) &&& ones width) := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < width
    · have h : center (i+k) = center (r+k) :=
        Classical.byContradiction fun ne => same ⟨k,hk,ne⟩
      simp only [Nat.testBit_and, Nat.testBit_shiftRight,
        history_bit (show i+k < N by omega), history_bit (show r+k < N by omega), h]
    · simp [Nat.testBit_and, hk]
  simp [eq] at diff

/-- The suffix 01001000100 begins for the first time at tick 1,013. -/
theorem center_suffix : Fresh center 1013 11 := by
  apply check_fresh (N := 1024) (by decide)
  decide +kernel

/-- Any sequential generator reproducing this prefix needs 1,014 states. -/
theorem center_states (rep : RepeatsBy x M) (correct : ∀ t < 1024, x t = center t) :
    1014 ≤ M :=
  center_suffix.bound rep (by decide) correct

/-- The same obstruction applies to a predictor reading both outgoing edges. -/
theorem center_edge_states (e : Encoding) (w : List Bool) (a b : Int)
    (o : Edges.Observer m) (out : Fin m × Edges.View → Bool)
    (correct : ∀ t < 1024, out (Edges.state e w a b o t) = center t) :
    1014 ≤ 2^Edges.span e w a b * m :=
  center_states (edge_machine e w a b o out) correct

/-- Traverse states 0,...,m-1 and then return to b. -/
private def nextState (b s : Fin m) : Fin m :=
  if h : s.val + 1 < m then ⟨s.val + 1, h⟩ else b

private def visit (b : Fin m) : Nat → Fin m
  | 0 => ⟨0, by have := b.isLt; omega⟩
  | t+1 => nextState b (visit b t)

private theorem visit_before (b : Fin m) (lt : k < m) : (visit b k).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq := ih (by omega)
    simp [visit, nextState, eq, lt]

private theorem visit_after (b : Fin m) (t : Nat) : visit b (m+t) = visit b (b.val+t) := by
  induction t with
  | zero =>
    have pos := b.isLt
    have last := visit_before (k := m-1) b (by omega)
    have turn : visit b m = b := by
      calc
        _ = visit b ((m-1)+1) := by rw [show m-1+1 = m by omega]
        _ = b := by rw [visit, nextState, dif_neg (by omega)]
    exact turn.trans (Fin.ext (visit_before b b.isLt)).symm
  | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, visit, visit, ih]

/-- A binary output map on a deterministic m-state machine. -/
def Generates (x : Nat → Bool) (N m : Nat) :=
  ∃ (s : Nat → Fin m) (next : Fin m → Fin m) (out : Fin m → Bool),
    (∀ t, s (t+1) = next (s t)) ∧ (∀ t < N, out (s t) = x t)

theorem Generates.bound (gen : Generates center 1024 m) : 1014 ≤ m := by
  obtain ⟨s,next,out,step,correct⟩ := gen
  exact center_states (machine s next step out) correct

/-- A repeated suffix suffices to generate the entire prefix, including
the case where the two copies overlap. -/
theorem loop_generator (b : Fin m) (copy : ∀ j, m+j < N → x (m+j) = x (b.val+j)) :
    Generates x N m := by
  refine ⟨visit b, nextState b, fun i => x i.val, fun _ => rfl, ?_⟩
  intro t ht
  change x (visit b t).val = x t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < m
    · rw [visit_before b lt]
    let j := t-m
    have sum : m+j = t := by unfold j; omega
    have back := copy j (by omega)
    rw [sum] at back
    have same : visit b t = visit b (b.val+j) := by simpa [sum] using visit_after b j
    rw [same, ih _ (by omega) (by omega), back]

/-- One equality compares the continuation with a previous state. -/
theorem check_generator (b : Fin m)
    (check : history N >>> m = ((history N >>> b.val) &&& ones (N-m))) :
    Generates center N m := by
  apply loop_generator b
  intro j hj
  have eq := congrArg (fun v => Nat.testBit v j) check
  simpa [Nat.testBit_and, Nat.testBit_shiftRight, ones_bit, show j < N-m by omega,
    history_bit hj, history_bit (show b.val+j < N by omega)] using eq

/-- The optimal 1,014-state path loops back to state 965. -/
theorem center_generator : Generates center 1024 1014 := by
  apply check_generator ⟨965, by decide⟩
  decide +kernel

def pair (t : Nat) := (center t, run Counter.one t (-1))

/-- Every pair block starting at r of length r is new. Otherwise recovering
site -r at the two starting times equates the moving left edge to a blank. -/
theorem pair_fresh (r : Nat) : Fresh pair r r := by
  intro i hi
  apply Classical.byContradiction
  intro same
  have eq : run Counter.one r (0-1-↑(r-1 : Nat)) =
      run Counter.one i (0-1-↑(r-1 : Nat)) := by
    apply Center.recover
    intro k hk
    have val : pair (i+k) = pair (r+k) := Classical.byContradiction fun ne =>
      same ⟨k,by omega,ne⟩
    rw [← run_add, ← run_add]
    exact ⟨congrArg Prod.fst val.symm, congrArg Prod.snd val.symm⟩
  rw [show (0:Int)-1-↑(r-1 : Nat) = 0-↑r by omega,
    (Center.single.after r).1, (Center.single.after i).2 _ (by omega)] at eq
  contradiction

/-- An unbounded family of bounds for the *two*-column task. -/
theorem pair_states {f : Nat → Bool × Bool} (rep : RepeatsBy f M)
    (correct : ∀ t < N, f t = pair t) : N/2 < M :=
  (pair_fresh (N/2)).bound rep (by omega) correct

/-! ## Exact connection to the nonperiodicity question

A finite recurrence of order d has at most 2^d distinct length-d windows.
Before the end of the prefix, equal windows have identical continuations.
These observations turn a new block into a lower bound without assuming
a recurrence valid beyond the prefix.
-/

private theorem taps_eq {i j : Nat} (same : ∀ u ∈ a, x (i+u) = x (j+u)) :
    taps x a i = taps x a j := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    rw [taps, taps, same u (by simp), ih (fun v hv => same v (by simp [hv]))]

theorem LinearOn.fresh_bound {width : Nat} (h : LinearOn x N d a)
    (first : Fresh x r width) (fits : r+width ≤ N) : r < 2^d := by
  let code (i : Nat) := pack (fun u => x (i+u)) d
  obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate (2^d) code (fun _ => pack_lt ..)
  have next (k : Nat) (hk : j+k < N) : x (i+k) = x (j+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases short : k < d
      · simpa [code, pack_bit, short] using congrArg (fun v => Nat.testBit v k) eq
      let s := k-d
      have sum : s+d = k := by unfold s; omega
      have left := h.2 (i+s) (by omega)
      have right := h.2 (j+s) (by omega)
      rw [Nat.add_assoc, sum] at left right
      rw [left, right]
      apply taps_eq
      intro u hu
      have := h.1 u hu
      rw [Nat.add_assoc, Nat.add_assoc]
      exact ih (s+u) (by omega) (by omega)
  apply Classical.byContradiction
  intro small
  obtain ⟨k,hk,ne⟩ := first (i+(r-j)) (by omega)
  have same := next (r-j+k) (by omega)
  rw [← Nat.add_assoc, show j+(r-j+k) = r+k by omega] at same
  exact ne same

/-- If no tail repeats, then every starting time is the first occurrence
of some finite block. The width need not be bounded uniformly. -/
theorem center_fresh (none : ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p)
    (r : Nat) : ∃ width, Fresh center r width := by
  have diff (i : Nat) (hi : i < r) : ∃ k, center (i+k) ≠ center (r+k) := by
    apply Classical.byContradiction
    intro same
    apply none
    refine ⟨i,r-i,by omega,?_⟩
    intro t ht
    have e : center (i+(t-i)) = center (r+(t-i)) :=
      Classical.byContradiction fun ne => same ⟨t-i,ne⟩
    rw [show i+(t-i) = t by omega, show r+(t-i) = t+(r-i) by omega] at e
    exact e.symm
  have upto (n : Nat) (le : n ≤ r) :
      ∃ w, ∀ i < n, ∃ k < w, center (i+k) ≠ center (r+k) := by
    induction n with
    | zero => exact ⟨0, fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨w,old⟩ := ih (by omega)
      obtain ⟨k,hk⟩ := diff n le
      refine ⟨max w (k+1), ?_⟩
      intro i hi
      by_cases last : i = n
      · subst i
        exact ⟨k,by omega,hk⟩
      obtain ⟨j,hj,ne⟩ := old i (by omega)
      exact ⟨j,by omega,ne⟩
  exact upto r (Nat.le_refl _)

/-- Problem 1 is equivalent to unbounded minimum recurrence order on
finite prefixes. Both coefficients and order may vary with prefix length. -/
theorem unbounded_order_iff :
    (∀ M : Nat, ∃ N, ∀ d a, LinearOn center N d a → M < d) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p := by
  constructor
  · rintro large ⟨T,p,pos,rep⟩
    obtain ⟨N,h⟩ := large (T+p)
    apply Nat.lt_irrefl (T+p)
    apply h _ [T]
    constructor
    · simp [pos]
    intro k _
    simpa [center, taps, ← Nat.add_assoc] using rep (k+T) (by omega)
  · intro none M
    obtain ⟨w,first⟩ := center_fresh none (2^M)
    refine ⟨2^M+w, fun d a h => ?_⟩
    have lt := h.fresh_bound first (Nat.le_refl _)
    exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) le) lt

/-- The analogous equivalence for deterministic sequential state counts.
This machine takes no time input and emits one bit at each step. -/
theorem unbounded_states_iff :
    (∀ M : Nat, ∃ N, ∀ m, Generates center N m → M < m) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p := by
  constructor
  · rintro large ⟨T,p,pos,rep⟩
    obtain ⟨N,h⟩ := large (T+p)
    apply Nat.lt_irrefl (T+p)
    apply h
    apply loop_generator ⟨T,by omega⟩
    intro j _
    change center (T+p+j) = center (T+j)
    rw [show T+p+j = T+j+p by omega]
    exact rep (T+j) (by omega)
  · intro none M
    obtain ⟨width,first⟩ := center_fresh none M
    refine ⟨M+width, ?_⟩
    rintro m ⟨s,next,out,step,correct⟩
    exact first.bound (machine s next step out) (Nat.le_refl _) correct

/-- Two short fits on consecutive prefixes force the older rule to keep
working. Otherwise its residual furnishes an XOR witness against the new one. -/
theorem LinearOn.extend {e : Nat} {b : List Nat}
    (old : LinearOn x N d a) (new : LinearOn x (N+1) e b) (short : d+e ≤ N) :
    LinearOn x (N+1) d a := by
  refine ⟨old.1, ?_⟩
  intro t ht
  by_cases before : t+d < N
  · exact old.2 t before
  apply Classical.byContradiction
  intro mismatch
  have within (i) (hi : i ∈ d :: a) : t+i < N+1 := by
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · have := old.1 i h
      omega
  have zero (j) (hj : j < t) : taps x (d :: a) j = false := by
    rw [taps, old.2 j (by omega)]
    simp
  have one : taps x (d :: a) t = true := by
    rw [taps]
    exact (show ∀ u v : Bool, u ≠ v → (u ^^ v) = true by decide) _ _ mismatch
  have := new.bound within zero one
  omega

/-- With a time-independent transition function, a repeated state gives
a single-tap recurrence whose order is at most the state count. -/
theorem Generates.linear (gen : Generates x N m) :
    ∃ d ≤ m, ∃ a, LinearOn x N d a := by
  obtain ⟨s,next,out,step,correct⟩ := gen
  obtain ⟨i,j,lt,le,eq⟩ := machine s next step out
  refine ⟨j,le,[i],by simpa using lt,?_⟩
  intro k hk
  have h : out (s (i+k)) = out (s (j+k)) := eq k
  rw [correct _ (by omega), correct _ (by omega)] at h
  simpa [taps, Nat.add_comm] using h.symm

/-- Even allowing different coefficients at each length, the minimum
order must reach at least half the length infinitely often exactly when
the center has no periodic tail. No time bound for random access follows. -/
theorem half_order_iff :
    (∀ B : Nat, ∃ N ≥ B, ∀ d a, LinearOn center N d a → N ≤ 2*d) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p := by
  rw [← unbounded_order_iff]
  constructor
  · intro often M
    obtain ⟨N,le,h⟩ := often (2*M+1)
    exact ⟨N, fun d a fit => by have := h d a fit; omega⟩
  · intro large B
    apply Classical.byContradiction
    intro fail
    have small (N : Nat) (le : B ≤ N) : ∃ d a, LinearOn center N d a ∧ 2*d < N := by
      apply Classical.byContradiction
      intro none
      exact fail ⟨N,le,fun d a fit => Nat.le_of_not_gt fun h => none ⟨d,a,fit,h⟩⟩
    obtain ⟨d,a,first,short⟩ := small B (Nat.le_refl _)
    have persist (N : Nat) : LinearOn center (B+N) d a := by
      induction N with
      | zero => exact first
      | succ N ih =>
        obtain ⟨e,b,new,tiny⟩ := small (B+N+1) (by omega)
        exact ih.extend new (by omega)
    obtain ⟨N,bigger⟩ := large d
    have fit : LinearOn center N d a :=
      ⟨first.1, fun k hk => (persist N).2 k (by omega)⟩
    exact Nat.lt_irrefl _ (bigger d a fit)

/-- The same half-length criterion holds for minimum sequential states. -/
theorem half_states_iff :
    (∀ B : Nat, ∃ N ≥ B, ∀ m, Generates center N m → N ≤ 2*m) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p := by
  constructor
  · intro often
    apply unbounded_states_iff.mp
    intro M
    obtain ⟨N,le,h⟩ := often (2*M+1)
    exact ⟨N, fun m gen => by have := h m gen; omega⟩
  · intro none B
    obtain ⟨N,le,h⟩ := half_order_iff.mpr none B
    refine ⟨N,le,?_⟩
    intro m gen
    obtain ⟨d,dm,a,fit⟩ := gen.linear
    have := h d a fit
    omega

end Rule30.PrizeLinear
