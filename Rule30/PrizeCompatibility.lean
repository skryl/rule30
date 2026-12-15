import Rule30.PrizeSurvivors
import Rule30.PrizeLinear

/-!
How many left words can produce one prescribed temporal trace, even
when the entire right exterior is chosen separately for each word?
At a zero, the right neighbor is revealed. At a one, it is masked.
Remembering one forced bit at the next tick suffices for a uniform
exponential saving over all 2^n possible left words.
-/
namespace Rule30.Center.Compatibility
open Boundary Plan.Packed

inductive Right where
  | free
  | high
  | low

private def Right.allows : Right → Bool → Prop
  | .free, _ => True
  | .high, b => b = true
  | .low, b => b = false

private def put (b : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => b
  | t+1 => f t

/-- Every possible temporal word at the immediate left neighbor.
Only the first n bits of a returned function are used. -/
def paths (c : Nat → Bool) : Nat → Nat → Right → List (Nat → Bool)
  | 0, _, _ => [fun _ => false]
  | n+1, s, flag =>
    let bit := c (s+1)
    if c s then
      let next := match flag with
        | .high => Right.low
        | _ => Right.free
      (paths c n (s+1) next).map (put (!bit))
    else
      let dark := (paths c n (s+1) .free).map (put bit)
      let lit := (paths c n (s+1) .high).map (put (!bit))
      match flag with
      | .free => dark ++ lit
      | .high => lit
      | .low => dark

variable {x : Row} {i : Int} {c : Nat → Bool} {n s : Nat}

private theorem complete {flag : Right}
    (input : ∀ t ≤ n, run x (s+t) i = c (s+t))
    (ok : flag.allows (run x s (i+1))) :
    ∃ f ∈ paths c n s flag, ∀ t < n, f t = run x (s+t) (i-1) := by
  induction n generalizing flag s with
  | zero => exact ⟨_,List.mem_singleton_self _,by intros; omega⟩
  | succ n ih =>
    have seen : run x s i = c s := input 0 (by omega)
    have left : run x s (i-1) = (c (s+1) ^^ (c s || run x s (i+1))) := by
      rw [← show run x (s+1) i = c (s+1) from input 1 (by omega), run, step,
        localRule, seen, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have next (on : run x s (i+1) = true) : run x (s+1) (i+1) = !c s := by
      rw [run,step,localRule,Int.add_sub_cancel,on,seen]
      cases c s <;> rfl
    have tail (t : Nat) (lt : t ≤ n) : run x (s+1+t) i = c (s+1+t) := by
      rw [show s+1+t=s+(t+1) by omega]
      exact input _ (by omega)
    have go (r : Right) (ready : r.allows (run x (s+1) (i+1)))
        (step : ∀ f ∈ paths c n (s+1) r, put (run x s (i-1)) f ∈ paths c (n+1) s flag) :
        ∃ f ∈ paths c (n+1) s flag, ∀ t < n+1, f t = run x (s+t) (i-1) := by
      obtain ⟨f,mem,h⟩ := ih tail ready
      refine ⟨_,step f mem,?_⟩
      rintro (_|t) lt
      · rfl
      · rw [put, h t (by omega),show s+1+t=s+(t+1) by omega]
    cases a : c s with
    | true =>
      cases flag with
      | high =>
        apply go .low (show run x (s+1) (i+1) = false by rw [next ok,a];rfl)
        intro f mem
        simp only [paths,a,if_true,left,Bool.true_or,Bool.xor_true]
        exact List.mem_map_of_mem mem
      | free | low =>
        apply go .free trivial
        intro f mem
        simp only [paths,a,if_true,left,Bool.true_or,Bool.xor_true]
        exact List.mem_map_of_mem mem
    | false =>
      cases b : run x s (i+1) with
      | false =>
        apply go .free trivial
        intro f mem
        cases flag <;> simp [Right.allows,b] at ok
        · simp only [paths,a,b,left,Bool.false_or,Bool.xor_false, Bool.false_eq_true,
            if_false, List.mem_append]
          exact .inl (List.mem_map_of_mem mem)
        · simp only [paths,a,b,left,Bool.false_or,Bool.xor_false, Bool.false_eq_true,if_false]
          exact List.mem_map_of_mem mem
      | true =>
        apply go .high (show run x (s+1) (i+1) = true by rw [next b,a];rfl)
        intro f mem
        cases flag <;> simp [Right.allows,b] at ok
        · simp only [paths,a,b,left,Bool.false_or,Bool.xor_true,Bool.false_eq_true,
            if_false, List.mem_append]
          exact .inr (List.mem_map_of_mem mem)
        · simp only [paths,a,b,left,Bool.false_or,Bool.xor_true,Bool.false_eq_true,if_false]
          exact List.mem_map_of_mem mem

/-- A computable cover, allowing duplicates. Bit zero is the closest
left cell. No hypothesis on the initial right half-line is needed. -/
def cover (c : Nat → Bool) (n : Nat) :=
  (paths c n 0 .free).map fun f => decode n (pack f n) (pack c n)

theorem cover_complete (input : ∀ t ≤ n, run x t i = c t) :
    leftWord x i n ∈ cover c n := by
  obtain ⟨f,mem,h⟩ := complete (flag:=.free) (s:=0) (x:=x) (i:=i)
    (n:=n) (c:=c) (by simpa using input) trivial
  simp only [Nat.zero_add] at h
  apply List.mem_map.mpr
  refine ⟨f,mem,Survivors.decode_spatial ?_ ?_⟩
  · intro t lt
    simp [pack_bit, lt, h t lt]
  · intro t lt
    simp [pack_bit,lt,h t lt,input t (by omega)]

/- The six inequalities are closed under either input letter. With
F,H,L denoting the three path counts for the remaining suffix, a
zero gives (F+H,H,F), a one gives (F,L,F). Scaling by 25/34 at
every step keeps the normalized counts in this bounded region. -/
private def Bound (f h l b : Nat) :=
  f ≤ b ∧ 25*(f+h) ≤ 34*b ∧ 625*(f+2*h) ≤ 1156*b ∧
  15625*(f+3*h) ≤ 39304*b ∧ 15625*(f+2*l) ≤ 39304*b ∧
  390625*(f+3*l) ≤ 1336336*b

private theorem low {f h l b : Nat} (ok : Bound f h l b) :
    Bound (25*(f+h)) (25*h) (25*f) (34*b) := by
  unfold Bound at *
  omega

private theorem high {f h l b : Nat} (ok : Bound f h l b) :
    Bound (25*f) (25*l) (25*f) (34*b) := by
  unfold Bound at *
  omega

private theorem capped (c : Nat → Bool) (n s : Nat) :
    Bound (8 * (paths c n s .free).length * 25^n)
          (8 * (paths c n s .high).length * 25^n)
          (8 * (paths c n s .low).length * 25^n)
          (13 * 34^n) := by
  induction n generalizing s with
  | zero => simp [paths,Bound]
  | succ n ih =>
    have h := ih (s+1)
    cases a : c s
    · simp only [paths,a,Bool.false_eq_true,if_false,List.length_append,List.length_map,
        Nat.pow_succ, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]
      have step := low h
      rw [Nat.mul_add] at step
      unfold Bound at step ⊢
      omega
    · simp only [paths,a,if_true,List.length_map,Nat.pow_succ,← Nat.mul_assoc]
      have step := high h
      unfold Bound at step ⊢
      omega

theorem cover_size (c : Nat → Bool) (n : Nat) :
    8 * (cover c n).length * 25^n ≤ 13 * 34^n := by
  rw [cover,List.length_map]
  exact (capped c n 0).1

/-- A k-bit string, followed by repetitions of its last p bits. -/
def replay (k p u t : Nat) : Bool :=
  u.testBit (if t < k then t else k-p + (t-(k-p))%p)

variable {k m : Nat}

theorem replay_exists (rep : PrizeLinear.RepeatsBy c k) :
    ∃ j < k, ∃ u < 2^k, ∀ t, c t = replay k (j+1) u t := by
  obtain ⟨a,b,ab,bk,period⟩ := rep
  let p := b-a
  have pos : 0 < p := by unfold p; omega
  have start : a+p=b := by unfold p; omega
  have many (s : Nat) (late : a ≤ s) (r : Nat) : c (s+p*r) = c s := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have eq := period (s+p*r-a)
      rw [show a+(s+p*r-a)=s+p*r by omega, show b+(s+p*r-a)=s+p*r+p by omega] at eq
      exact eq.symm.trans ih
  refine ⟨p-1, by omega, pack c k, pack_lt c k, ?_⟩
  intro t
  by_cases early : t < k
  · simp [replay, pack_bit, early]
  let s := k-p + (t-(k-p))%p
  have bound := Nat.mod_lt (t-(k-p)) pos
  have lt : s < k := by unfold s; omega
  have eq : s+p*((t-(k-p))/p) = t := by
    unfold s
    have := Nat.mod_add_div (t-(k-p)) p
    omega
  have h := many s (by unfold s; omega) ((t-(k-p))/p)
  rw [eq] at h
  unfold replay
  rw [if_neg early, show p-1+1=p by omega,pack_bit,decide_eq_true lt,Bool.true_and]
  exact h

/-- A common cover for all traces generated by at most k states.
The right exterior and the machine may both depend on the left word. -/
def pool (k n : Nat) : List Nat :=
  (List.range k).flatMap fun j =>
    (List.range (2^k)).flatMap fun u => cover (replay k (j+1) u) n

theorem pool_complete (rep : PrizeLinear.RepeatsBy c k)
    (ok : ∀ t ≤ n, c t = run x t i) :
    leftWord x i n ∈ pool k n := by
  obtain ⟨j,jk,u,uk,eq⟩ := replay_exists rep
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr jk,List.mem_flatMap.mpr
    ⟨u,List.mem_range.mpr uk,cover_complete ?_⟩⟩
  intro t le
  exact (ok t le).symm.trans (eq t)

theorem pool_machine (gen : PrizeLinear.Generates (fun t => run x t i) (n+1) m)
    (small : m ≤ k) : leftWord x i n ∈ pool k n := by
  obtain ⟨s,next,out,step,ok⟩ := gen
  obtain ⟨a,b,lt,le,h⟩ := PrizeLinear.machine s next step out
  exact pool_complete (c:=fun t => out (s t)) ⟨a,b,lt,Nat.le_trans le small,h⟩
    (fun t ht => ok t (by omega))

theorem pool_period {T p : Nat} (rep : Repeats x i T p) (pos : 0 < p)
    (small : T+p ≤ k) (n : Nat) : leftWord x i n ∈ pool k n := by
  refine pool_complete (c:=fun t => run x t i) ⟨T,T+p,by omega,small,?_⟩ (fun _ _ => rfl)
  intro s
  change run x (T+s) i = run x (T+p+s) i
  rw [show T+p+s=T+s+p by omega, rep _ (by omega)]

private theorem total (A B D : Nat) (f : Nat → List Nat) (l : List Nat)
    (each : ∀ u, A*(f u).length*B ≤ D) :
    A*(l.flatMap f).length*B ≤ l.length*D := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.succ_mul,Nat.add_comm _ D]
    exact Nat.add_le_add (each u) ih

theorem pool_size (k n : Nat) :
    8 * (pool k n).length * 25^n ≤ k * (2^k * (13 * 34^n)) := by
  unfold pool
  conv => rhs; lhs; rw [← (show (List.range k).length = k from List.length_range)]
  apply total
  intro j
  conv => rhs; lhs; rw [← (show (List.range (2^k)).length = 2^k from List.length_range)]
  apply total
  exact fun _ => cover_size _ _


/-- A single test covering short descriptions of the first n+1 samples
from **any** initial row with this packed left half. -/
def possible (k n z : Nat) := decide (z % 2^n ∈ pool k n)

theorem possible_machine {z : Nat} (code : Encodes x i z)
    (gen : PrizeLinear.Generates (fun t => run x t i) (n+1) m) (small : m ≤ k) :
    possible k n z = true := by
  rw [possible,decide_eq_true_eq,Survivors.residue_word code]
  exact pool_machine gen small

theorem possible_count (s k n : Nat) :
    8 * Survivors.count s n (possible k n) * 25^n ≤ k * (2^k * (13 * 34^n)) := by
  have h := Survivors.residue_count s n (pool k n)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) (pool_size k n)

/-- Among any 4^k consecutive inputs the fraction admitting k states for
2k+1 samples is at most (13/8) k (578/625)^k. -/
theorem half_count (s k : Nat) :
    8 * Survivors.count s (2*k) (possible k (2*k)) * 625^k ≤
      13 * k * 4^k * 578^k := by
  have h := possible_count s k (2*k)
  rw [Nat.pow_mul,Nat.pow_mul] at h
  rw [Nat.mul_assoc _ (4^k),← Nat.mul_pow,show 4*578 = 2*34^2 by decide,Nat.mul_pow]
  rw [show 25^2 = 625 by decide] at h
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

theorem example_count (s : Nat) :
    10 * Survivors.count s 200 (possible 100 200) < 2^200 := by
  have h := half_count s 100
  change 8 * Survivors.count s 200 (possible 100 200) * 625^100 ≤
      13 * 100 * 4^100 * 578^100 at h
  omega

end Rule30.Center.Compatibility
