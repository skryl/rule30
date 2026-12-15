import Rule30.PrizeAutomata
import Rule30.PrizeLinear

/-!
A binary DFAO for one infinite word need not generate a periodic word.
What if the number of states is bounded uniformly over all offsets?

For fixed a and N the machine receives t and must predict f(a+t) for
0 ≤ t < N. The transition table, outputs and initial state may all
depend on a and N. We prove an equivalence with eventual periodicity
and an unconditional lower bound for the two neighboring traces.
-/
namespace Rule30.PrizeShift
open PrizeAutomata PrizeLinear

variable {m n a N T p : Nat} {f : Nat → Bool}

def Fits (m : Nat) (f : Nat → Bool) (a N : Nat) :=
  ∃ M : Machine m, ∀ t < N, M.out (M.state t) = f (a+t)

private def pad (M : Machine n) (le : n ≤ m) : Machine m where
  initial := M.initial.castLE le
  step q b := if h : q.val < n then (M.step ⟨q.val,h⟩ b).castLE le else M.initial.castLE le
  out q := if h : q.val < n then M.out ⟨q.val,h⟩ else false

/-- Extra states can remain unreachable. -/
theorem Fits.mono (h : Fits n f a N) (le : n ≤ m) : Fits m f a N := by
  obtain ⟨M,exactOn⟩ := h
  have next (q : Fin n) (b : Bool) :
      (pad M le).step (q.castLE le) b = (M.step q b).castLE le := by
    simp [pad]
  have state (t : Nat) : (pad M le).state t = (M.state t).castLE le := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rw [Machine.state, Machine.state.eq_1 M]
      split
      · exact next _ _
      · rw [ih (t/2) (by omega),next]
  refine ⟨pad M le, ?_⟩
  intro t lt
  rw [state, ← exactOn t lt]
  simp [pad]

private theorem digit_lt {x y u v : Nat} (l : x < u) (r : y < v) : x + u*y < u*v := by
  have h := Nat.mul_le_mul_left u r
  rw [Nat.mul_succ] at h
  omega

private theorem decode {x y u v B : Nat} (lx : x < B) (lu : u < B)
    (eq : x + B*y = u + B*v) : x = u ∧ y = v := by
  have pos : 0 < B := by omega
  have a := congrArg (· % B) eq
  have b := congrArg (· / B) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt lu] at a
  simp only [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lx, Nat.div_eq_of_lt lu,
    Nat.zero_add] at b
  exact ⟨a,b⟩

private def row (M : Machine m) (q : Fin m) :=
  (M.out q).toNat + 2*((M.step q false).val + m*(M.step q true).val)

private theorem row_lt (M : Machine m) (q : Fin m) : row M q < 2*(m*m) :=
  digit_lt (Nat.lt_succ_of_le (M.out q).toNat_le)
    (digit_lt (M.step q false).isLt (M.step q true).isLt)

private def table (M : Machine m) : Nat → Nat
  | 0 => 0
  | k+1 => if h : k < m then row M ⟨k,h⟩ + 2*(m*m)*table M k else 0

private theorem table_lt (M : Machine m) {k : Nat} (le : k ≤ m) :
    table M k < (2*(m*m))^k := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    rw [table, dif_pos (by omega), Nat.pow_succ']
    exact digit_lt (row_lt ..) (ih (by omega))

private theorem rows {A B : Machine m} {k : Nat} (le : k ≤ m) (eq : table A k = table B k)
    (q : Fin m) (lt : q.val < k) : row A q = row B q := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [table, table, dif_pos (by omega), dif_pos (by omega)] at eq
    obtain ⟨last,rest⟩ := decode (row_lt ..) (row_lt ..) eq
    by_cases early : q.val < k
    · exact ih (by omega) rest early
    rwa [show q = ⟨k,by omega⟩ from Fin.ext (show q.val=k by omega)]

/-- Each labeled state has two transition targets and one output bit.
The initial state is a further choice among the m labels. -/
def descriptions (m : Nat) := m * (2*(m*m))^m

private def code (M : Machine m) := M.initial.val + m * table M m

private theorem code_lt (M : Machine m) : code M < descriptions m :=
  digit_lt M.initial.isLt (table_lt M (Nat.le_refl _))

private theorem identify {A B : Machine m} (eq : code A = code B) : A = B := by
  obtain ⟨start,tab⟩ := decode A.initial.isLt B.initial.isLt eq
  have info (q : Fin m) :=
    decode (Nat.lt_succ_of_le (A.out q).toNat_le) (Nat.lt_succ_of_le (B.out q).toNat_le)
      (rows (Nat.le_refl _) tab q q.isLt)
  have out : A.out = B.out := by
    funext q
    have h := (info q).1
    cases e : A.out q <;> cases d : B.out q <;> simp_all only [e,d] <;> contradiction
  have step : A.step = B.step := by
    funext q b
    obtain ⟨l,r⟩ := decode (A.step q false).isLt (B.step q false).isLt (info q).2
    cases b
    · exact Fin.ext l
    · exact Fin.ext r
  cases A
  cases B
  rw [Machine.mk.injEq]
  exact ⟨Fin.ext start,step,out⟩

/-- Equal future traces stay equal when both prefixes are doubled
and the same digit is appended. -/
private def Same (f : Nat → Bool) (s t : Nat) := ∀ j, f (s+j) = f (t+j)

private theorem Same.append {s t : Nat} (eq : Same f s t) (b : Bool) :
    Same f (2*s+b.toNat) (2*t+b.toNat) := by
  intro j
  rw [show 2*s+b.toNat+j = s+(s+b.toNat+j) by omega,eq,
    show t+(s+b.toNat+j) = s+(t+b.toNat+j) by omega,eq]
  congr 1
  omega

theorem periodic (pos : 0 < p) (rep : ∀ t ≥ T, f (t+p) = f t) (a N : Nat) :
    Fits (T+p) f a N := by
  have pick (t : Nat) : ∃ q : Fin (T+p), Same f t q.val := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t < T+p
      · exact ⟨⟨t,small⟩, fun _ => rfl⟩
      obtain ⟨q,h⟩ := ih (t-p) (by omega)
      refine ⟨q,fun j => ?_⟩
      rw [show t+j = t-p+j+p by omega, rep _ (by omega), h]
  let q := fun t => Classical.choose (pick t)
  have hit (t : Nat) : Same f t (q t).val := Classical.choose_spec (pick t)
  let M : Machine (T+p) := {
    initial := ⟨0,by omega⟩
    step := fun r b => q (2*r.val+b.toNat)
    out := fun r => f (r.val+a) }
  have state (t : Nat) : Same f t (M.state t).val := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rw [Machine.state]
      split
      · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
        · exact hit 0
        · exact hit 1
      · let b := decide (t%2 = 1)
        have digit : 2*(t/2)+b.toNat = t := by
          by_cases h : t%2 = 1
          · simp [b,h]; omega
          · simp [b,h]; omega
        have h := (ih (t/2) (by omega)).append b
        rw [digit] at h
        exact fun j => (h j).trans (hit _ j)
  refine ⟨M, ?_⟩
  intro t _
  rw [Nat.add_comm a t]
  exact (state t a).symm

private theorem finite {P : Nat → Nat → Prop} (k : Nat)
    (existsAt : ∀ t ≤ k, ∃ i, P t i) :
    ∃ N, ∀ t ≤ k, ∃ i < N, P t i := by
  induction k with
  | zero =>
    obtain ⟨i,h⟩ := existsAt 0 (Nat.le_refl _)
    exact ⟨i+1,fun t ht => ⟨i,by omega,by rwa [show t=0 by omega]⟩⟩
  | succ k ih =>
    obtain ⟨N,earlier⟩ := ih (fun t ht => existsAt t (by omega))
    obtain ⟨i,h⟩ := existsAt (k+1) (Nat.le_refl _)
    refine ⟨max N (i+1),fun t ht => ?_⟩
    rcases Nat.eq_or_lt_of_le ht with rfl|lt
    · exact ⟨i,by omega,h⟩
    obtain ⟨j,small,z⟩ := earlier t (by omega)
    exact ⟨j,by omega,z⟩

private theorem distinguish (none : ¬ ∃ T p : Nat, 0 < p ∧ ∀ t ≥ T, f (t+p) = f t)
    (k : Nat) : ∃ N, ∀ u v, u < v → v ≤ k → ∃ j < N, f (u+j) ≠ f (v+j) := by
  have sep (v : Nat) : ∃ N, ∀ u ≤ k, ∃ j < N, u < v → f (u+j) ≠ f (v+j) := by
    apply finite
    intro u _
    by_cases lt : u < v
    · apply Classical.byContradiction
      intro all
      apply none
      refine ⟨u,v-u,by omega,fun t late => ?_⟩
      apply Classical.byContradiction
      intro ne
      refine all ⟨t-u,fun _ => ?_⟩
      rw [show u+(t-u) = t by omega, show v+(t-u) = t+(v-u) by omega]
      exact Ne.symm ne
    exact ⟨0,fun h => (lt h).elim⟩
  obtain ⟨N,cover⟩ := finite k (fun t _ => sep t)
  refine ⟨N,fun u v lt le => ?_⟩
  obtain ⟨L,small,h⟩ := cover v le
  obtain ⟨j,early,ne⟩ := h u (by omega)
  exact ⟨j,by omega,ne lt⟩

private theorem selectMachines (M : Nat) (all : ∀ a ≤ M, Fits m f a N) :
    ∃ A : Nat → Machine m, ∀ a ≤ M, ∀ t < N, (A a).out ((A a).state t) = f (a+t) := by
  let pick (a : Nat) := all (min a M) (Nat.min_le_right ..)
  refine ⟨fun a => Classical.choose (pick a), ?_⟩
  intro a le t ht
  have h := Classical.choose_spec (pick a) t ht
  exact h.trans (congrArg (fun u => f (u+t)) (Nat.min_eq_left le))

/-- Aperiodicity is equivalent to unbounded DFAO size for finite tables
with arbitrary fixed offsets. Each offset has an explicit search bound. -/
theorem shifts_iff :
    (∀ m, ∃ a ≤ descriptions m, ∃ N, ¬ Fits m f a N) ↔
    ¬ ∃ T p : Nat, 0 < p ∧ ∀ t ≥ T, f (t+p) = f t := by
  constructor
  · rintro large ⟨T,p,pos,rep⟩
    obtain ⟨a,_,N,no⟩ := large (T+p)
    exact no (periodic pos rep a N)
  · intro none m
    obtain ⟨N,apart⟩ := distinguish none (descriptions m)
    apply Classical.byContradiction
    intro fail
    have all (a : Nat) (le : a ≤ descriptions m) : Fits m f a N :=
      Classical.byContradiction fun no => fail ⟨a,le,N,no⟩
    obtain ⟨A,h⟩ := selectMachines _ all
    obtain ⟨a,b,lt,le,eq⟩ := Cascade.duplicate (descriptions m) (fun i => code (A i))
      (fun i => code_lt (A i))
    obtain ⟨t,small,ne⟩ := apart a b lt le
    apply ne
    rw [← h a (by omega) t small, ← h b le t small, identify eq]

theorem center_shifts_iff :
    (∀ m, ∃ a ≤ descriptions m, ∃ N, ¬ Fits m center a N) ↔
    ¬ ∃ T p, 0 < p ∧ Center.Repeats Counter.one 0 T p :=
  shifts_iff

def neighbor (t : Nat) := run Counter.one t (-1)

/-- An unconditional application of the moving-edge obstruction.
Even when each shift and each output may choose a different machine,
two m-state predictors cannot cover both columns on all these tables. -/
theorem pair_shift (m : Nat) :
    ∃ a ≤ (descriptions m)^2, ¬ (Fits m center a ((descriptions m)^2) ∧
      Fits m neighbor a ((descriptions m)^2)) := by
  let D := descriptions m
  let N := D^2
  apply Classical.byContradiction
  intro fail
  have all (a : Nat) (le : a ≤ N) : Fits m center a N ∧ Fits m neighbor a N :=
    Classical.byContradiction fun no => fail ⟨a,le,no⟩
  obtain ⟨A,l⟩ := selectMachines N (fun a le => (all a le).1)
  obtain ⟨B,r⟩ := selectMachines N (fun a le => (all a le).2)
  obtain ⟨a,b,lt,le,eq⟩ := Cascade.duplicate N (fun i => code (A i)+D*code (B i))
    (fun i => by rw [show N=D*D by simp [N,Nat.pow_succ]]; exact digit_lt (code_lt _) (code_lt _))
  obtain ⟨x,y⟩ := decode (code_lt _) (code_lt _) eq
  obtain ⟨j,small,ne⟩ := pair_fresh b a lt
  apply ne
  change (center (a+j),neighbor (a+j)) = (center (b+j),neighbor (b+j))
  rw [← l a (by omega) j (by omega), ← l b le j (by omega), identify x,
      ← r a (by omega) j (by omega), ← r b le j (by omega), identify y]

end Rule30.PrizeShift
