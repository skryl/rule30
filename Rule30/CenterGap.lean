import Rule30.Center
import Rule30.Plan.ShortAlarm

/-!
Finite exact preimage calculation for a prescribed time sequence.
The outer bit beyond the prefix is free at each tick. The sets
therefore overapproximate all possible right continuations.
-/
namespace Rule30.Center.Reverse

def word (x : Row) (i : Int) : Nat → Nat
  | 0 => 0
  | k+1 => (x i).toNat + 2 * word x (i+1) k

theorem short (x : Row) (i : Int) (k : Nat) : word x i k < 2^k := by
  induction k generalizing i with
  | zero => simp [word]
  | succ k ih =>
    rw [word,Nat.pow_succ]
    have h := ih (i+1)
    cases h : x i <;> simp <;> omega

theorem head (x : Row) (i : Int) (k : Nat) : word x i (k+1) % 2 = (x i).toNat := by
  rw [word]
  cases h : x i <;> simp <;> omega

theorem tail (x : Row) (i : Int) (k : Nat) : word x i (k+1) / 2 = word x (i+1) k := by
  rw [word]
  cases h : x i <;> simp <;> omega

theorem crop (x : Row) (i : Int) (k : Nat) : word x i (k+1) % 2^k = word x i k := by
  induction k generalizing i with
  | zero => simp [word]; omega
  | succ k ih =>
    have eq := Nat.mod_add_div (word x (i+1) (k+1)) (2^k)
    rw [ih] at eq
    have small := short x i (k+1)
    rw [word] at small
    rw [word,← eq]
    rw [show (x i).toNat+2*(word x (i+1) k+2^k*(word x (i+1) (k+1)/2^k)) =
         (x i).toNat+2*word x (i+1) k + 2^(k+1)*(word x (i+1) (k+1)/2^k) by
       rw [Nat.pow_succ,Nat.mul_add 2,← Nat.mul_assoc,Nat.mul_comm 2 (2^k)]; omega]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,word]

/-- Reconstruct n+2 input cells using n output cells and the final two input bits. -/
def invert (y e : Nat) : Nat → Nat
  | 0 => e
  | k+1 =>
    let x := invert (y/2) e k
    (y%2 ^^^ (if x%4 = 0 then 0 else 1)) + 2*x

theorem invert_ok (x : Row) (i : Int) (n : Nat) :
    invert (word (step x) (i+1) n) (word x (i+n) 2) n = word x i (n+2) := by
  induction n generalizing i with
  | zero => simp [invert]
  | succ n ih =>
    rw [invert,tail,show i+↑(n+1) = i+1+↑n by omega,ih,head]
    have mod : word x (i+1) (n+2)%4 =
        (x (i+1)).toNat+2*(x (i+1+1)).toNat := by
      rw [word,word]
      cases x (i+1) <;> cases x (i+1+1) <;> simp <;> omega
    rw [mod,step,localRule,Int.add_sub_cancel]
    conv => rhs;  rw [word]
    cases x i <;> cases x (i+1) <;> cases x (i+1+1) <;> rfl

def uniq : List Nat → Nat × List Nat
  | [] => (0,[])
  | j::js =>
    let p := uniq js
    if p.1.testBit j then p else (p.1 ||| (1 <<< j),j::p.2)

theorem uniq_spec (v : List Nat) (i : Nat) :
    ((uniq v).1.testBit i = true ↔ i ∈ (uniq v).2) ∧
    (i ∈ v → i ∈ (uniq v).2) := by
  induction v with
  | nil => simp [uniq]
  | cons j js ih =>
    rw [uniq]
    split
    · rename_i h
      refine ⟨ih.1,?_⟩
      intro member
      rcases List.mem_cons.mp member with rfl | rest
      · exact ih.1.mp h
      · exact ih.2 rest
    · simp only [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
        decide_eq_true_eq,List.mem_cons,ih.1]
      exact ⟨by rw [eq_comm (a:=j),or_comm],Or.imp_right ih.2⟩

def stepBack (n : Nat) (v : List Nat) (c : Bool) : List Nat :=
  (uniq (v.flatMap fun y => (List.range 4).flatMap fun e =>
    let p := invert y e n
    if p%2 = c.toNat then [(p/2) % 2^n] else [])).2

theorem stepBack_ok {x : Row} {i : Int} {v : List Nat} {n : Nat}
    (h : word (step x) (i+1) n ∈ v) :
    word x (i+1) n ∈ stepBack n v (x i) := by
  apply (uniq_spec _ _).2
  apply List.mem_flatMap.mpr
  refine ⟨_,h,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨word x (i+n) 2,List.mem_range.mpr (short _ _ 2),?_⟩
  simp only [invert_ok,head,tail,crop]
  simp

def many (n : Nat) (v : List Nat) (c : Bool) : Nat → List Nat
  | 0 => v
  | t+1 => many n (stepBack n v c) c t

theorem many_ok {x : Row} {i : Int} {v : List Nat} {n t : Nat} {c : Bool}
    (held : ∀ k < t, run x k i = c)
    (h : word (run x t) (i+1) n ∈ v) :
    word x (i+1) n ∈ many n v c t := by
  induction t generalizing v with
  | zero => exact h
  | succ t ih =>
    have prev := stepBack_ok (x:=run x t) h
    rw [held _ (by omega)] at prev
    exact ih (fun k hk => held k (by omega)) prev

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2000000 in
theorem impossible : ∀ b : Fin 8,
    many 14 (many 14 [0] true (b.val+1)) false 15 = [] := by
  decide +kernel

end Rule30.Center.Reverse

/-!
Temporal pulses separated by long gaps. A short pulse of 1s following
15 zeros cannot produce 14 consecutive blank sites immediately on its
right. This guarantees a reset before the next sufficiently isolated pulse.
-/
namespace Rule30.Center
open Reverse

variable {x : Row} {i : Int} {s b t : Nat}

def Holds (x : Row) (i : Int) (s n : Nat) (v : Bool) :=
  ∀ k < n, run x (s+k) i = v

theorem word_zero {k : Nat} (h : ∀ j : Nat, j < k → x (i+j) = false) :
    word x i k = 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have a : x i = false := by simpa using h 0 (by omega)
    have rest : word x (i+1) k = 0 := by
      apply ih
      intro j hj
      rw [show i+1+↑j = i+↑(j+1) by omega]
      exact h _ (by omega)
    rw [word,a,rest]
    rfl

theorem after_pulse (bPos : 0 < b) (small : b ≤ 8)
    (zeros : Holds x i s 15 false) (ones : Holds x i (s+15) b true) :
    word (run x (s+15+b)) (i+1) 14 ≠ 0 := by
  intro blank
  have pre : word (run x (s+15)) (i+1) 14 ∈ many 14 [0] true b := by
    apply many_ok
    · intro k hk
      rw [← run_add,ones k hk]
    · rw [← run_add,blank]
      simp
  have none : word (run x s) (i+1) 14 ∈ many 14 (many 14 [0] true b) false 15 := by
    apply many_ok
    · intro k hk
      rw [← run_add,zeros k hk]
    · rwa [← run_add]
  have no := impossible ⟨b-1,by omega⟩
  simp only [Nat.sub_add_cancel bPos] at no
  simp [no] at none

theorem stays (h : run x s (i+1) = true) (st : s ≤ t)
    (low : ∀ u : Nat, s ≤ u → u < t → run x u i = false) :
    run x t (i+1) = true := by
  induction t with
  | zero => rwa [show s=0 by omega] at h
  | succ t ih =>
    by_cases eq : s=t+1
    · rwa [eq] at h
    rw [run,step,localRule,Int.add_sub_cancel,low _ (by omega) (by omega),
      ih (by omega) (fun u hu hv => low _ hu (by omega))]
    rfl

def Ready (x : Row) (i : Int) (t : Nat) :=
  run x t (i+1) = true ∧ run x t (i+2) = false ∧ run x t (i+3) = true ∧
  run x t (i+4) = false ∧ run x t (i+5) = true

/-- A pulse after 15 zeros and a following gap of at least 31 zeros
prepare the same five cells at the next boundary, for every pulse length. -/
theorem recovered (bPos : 0 < b)
    (zeros : Holds x i s 15 false) (ones : Holds x i (s+15) b true)
    (room : s+15+b+31 ≤ t)
    (gap : ∀ u : Nat, s+15+b ≤ u → u < t → run x u i = false) :
    Ready x i t := by
  let a := s+15+b
  have found : ∃ k ≤ 13, run x (a+k) (i+1) = true := by
    by_cases small : b ≤ 8
    · apply Classical.byContradiction
      intro none
      have clear (k : Nat) (hk : k ≤ 13) :
          run (run x a) k i = false ∧ run (run x a) k (i+1) = false := by
        rw [← run_add]
        refine ⟨gap _ (by unfold a; omega) (by unfold a; omega),?_⟩
        cases e : run x (a+k) (i+1) with
        | false => rfl
        | true => exact False.elim (none ⟨k,hk,e⟩)
      apply after_pulse bPos small zeros ones
      apply word_zero
      intro j hj
      exact Plan.ShortAlarm.blank 13 clear _ (by omega) (by omega)
    · have long : Covered x i a := by
        refine ⟨a-9,by unfold a; omega,?_⟩
        intro j hj
        rw [show a-9+j = s+15+(b-9+j) by unfold a; omega]
        exact ones _ (by omega)
      refine ⟨1,by decide,?_⟩
      exact latch _ long 1 (fun k hk => gap _ (by unfold a; omega) (by unfold a; omega))
  obtain ⟨k,hk,h⟩ := found
  have hold (u : Nat) (lo : t-18 ≤ u) (hi : u ≤ t) : run x u (i+1) = true :=
    stays h (by unfold a; omega) (fun v hv vw => gap _ (by unfold a at hv; omega) (by omega))
  have pair (u : Nat) (lo : t-9 ≤ u) (hi : u ≤ t) :
      run x u (i+2) = false ∧ run x u (i+3) = true := by
    have z := reset (x:=x) (i:=i+1) (u-9)
      (fun k hk => hold _ (by omega) (by omega))
    rwa [show u-9+9=u by omega,show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at z
  have last := reset (x:=x) (i:=i+3) (t-9)
    (fun k hk => (pair _ (by omega) (by omega)).2)
  rw [show t-9+9=t by omega,show i+3+1=i+4 by omega,show i+3+2=i+5 by omega] at last
  exact ⟨hold _ (by omega) (by omega), (pair _ (by omega) (by omega)).1,
    (pair _ (by omega) (by omega)).2,last⟩

def driven (u : Nat) (c : Bool) := (c.toNat + 2*u) ^^^ (u ||| (u/2))

/-- After b high inputs switch permanently to low inputs. -/
def pulse (z b : Nat) : Nat → Nat
  | 0 => z
  | k+1 => driven (pulse z b k) (decide (k < b))

/-- Delay from the falling edge until the first high neighbor. -/
def delay (b : Nat) := if b=1 then 2 else if b=3 then 4 else if b=2 ∨ b=4 then 0 else 1

theorem table : ∀ r : Fin 8, ∀ z : Fin 32, ∀ k : Fin 5,
    let b := r.val+1
    k.val ≤ delay b →
      (pulse (21+32*z.val) b (b+k.val)).testBit 0 = decide (delay b ≤ k.val) := by
  decide +kernel

theorem word_bit {k n : Nat} (x : Row) (i : Int) (h : k < n) :
    (word x i n).testBit k = x (i+k) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.testBit_zero,head]
      cases e : x i <;> simp [e]
    | succ k =>
      rw [Nat.testBit_succ,tail,ih _ (by omega)]
      congr 1
      omega

theorem driven_bit (u : Nat) (k : Nat) (c : Bool) :
    (driven u c).testBit k =
      localRule (if k=0 then c else u.testBit (k-1)) (u.testBit k) (u.testBit (k+1)) := by
  rw [driven,Nat.testBit_xor,Nat.testBit_or,localRule,Nat.testBit_succ]
  cases k with
  | zero =>
    have e : (c.toNat+2*u).testBit 0 = c := by
      rw [Nat.testBit_zero]
      cases c <;> simp <;> omega
    simp [e]
  | succ k =>
    have e : (c.toNat+2*u)/2 = u := by
      cases c <;> simp <;> omega
    rw [Nat.testBit_succ,e,if_neg (by omega),Nat.add_sub_cancel]

theorem pulse_ok {n : Nat} (input : ∀ k < n, run x (s+k) i = decide (k < b))
    {j : Nat} (small : n+j < 10) :
    (pulse (word (run x s) (i+1) 10) b n).testBit j = run x (s+n) (i+1+j) := by
  induction n generalizing j with
  | zero => exact word_bit _ _ (by omega)
  | succ n ih =>
    have prev (j : Nat) := ih (j:=j) (fun k hk => input _ (by omega))
    rw [pulse,driven_bit,prev (j:=j) (by omega),prev (j:=j+1) (by omega),
      ← Nat.add_assoc,run,step]
    rw [show i+1+↑(j+1)=i+1+↑j+1 by omega]
    by_cases zero : j=0
    · subst j
      simp [input n (by omega)]
    rw [if_neg zero,prev (j:=j-1) (by omega),show i+1+↑(j-1)=i+1+↑j-1 by omega]

theorem Ready.word {t : Nat} (h : Ready x i t) :
    ∃ z : Fin 32, Reverse.word (run x t) (i+1) 10 = 21+32*z.val := by
  refine ⟨⟨Reverse.word (run x t) (i+6) 5,short _ _ 5⟩,?_⟩
  rcases h with ⟨a,b,c,d,e⟩
  rw [Reverse.word,Reverse.word,Reverse.word,Reverse.word,Reverse.word]
  simp only [show i+1+1=i+2 by omega, show i+2+1=i+3 by omega,show i+3+1=i+4 by omega,
    show i+4+1=i+5 by omega,show i+5+1=i+6 by omega,a,b,c,d,e]
  simp
  omega

theorem Ready.response (initial : Ready x i s) (bPos : 0 < b)
    (small : b ≤ 8) (high : Holds x i s b true)
    (time : s+b ≤ t) (low : ∀ u, s+b ≤ u → u < t → run x u i = false) :
    run x t (i+1) = decide (s+b+delay b ≤ t) := by
  obtain ⟨z,hz⟩ := initial.word
  have bd : delay b ≤ 4 ∧ b+delay b < 10 := by
    unfold delay
    split; omega; split; omega; split <;> omega
  have first (k : Nat) (hk : k ≤ delay b) (kt : s+b+k ≤ t) :
      run x (s+b+k) (i+1) = decide (delay b ≤ k) := by
    have input (r : Nat) (hr : r < b+k) : run x (s+r) i = decide (r < b) := by
      by_cases lt : r < b
      · simp [high r lt,lt]
      simp [lt,low (s+r) (by omega) (by omega)]
    have ans := table ⟨b-1,by omega⟩ z ⟨k,by omega⟩
    simp only [Nat.sub_add_cancel bPos,← hz] at ans
    have eq := pulse_ok (j:=0) input (by omega)
    rw [Int.natCast_zero,Int.add_zero,← Nat.add_assoc] at eq
    exact eq.symm.trans (ans hk)
  by_cases late : s+b+delay b ≤ t
  · have done := first _ (Nat.le_refl _) late
    rw [decide_eq_true late]
    exact stays (by simpa using done) late (fun u hu ht => low _ (by omega) ht)
  · have now := first (t-(s+b)) (by omega) (by omega)
    rw [Nat.add_sub_of_le time] at now
    rw [now]
    simp [late,show ¬delay b ≤ t-(s+b) by omega]

private theorem predict {a c r d : Nat}
    (ab : 14 ≤ a) (ac : a < c) (cr : c+31 ≤ r) (rd : r < d) (dt : d < t)
    (guard : ∀ u, a-14 ≤ u → u ≤ a → run x u i = false)
    (prev : ∀ u, a < u → u ≤ c → run x u i = true)
    (gap : ∀ u, c < u → u ≤ r → run x u i = false)
    (pulse : ∀ u, r < u → u ≤ d → run x u i = true)
    (tail : ∀ u, d < u → u ≤ t → run x u i = false) :
    run x t (i+1) = decide (d+1+delay (d-r) ≤ t) := by
  by_cases short : d-r ≤ 8
  · have ready : Ready x i (r+1) := by
      apply recovered (s:=a-14) (b:=c-a) (by omega)
      · intro k hk
        exact guard _ (by omega) (by omega)
      · intro k hk
        exact prev _ (by omega) (by omega)
      · omega
      · intro u hu hv
        exact gap _ (by omega) (by omega)
    have out := ready.response (b:=d-r) (by omega) short
      (fun k hk => pulse _ (by omega) (by omega)) (t:=t) (by omega)
      (fun u hu hv => tail _ (by omega) (by omega))
    rwa [show r+1+(d-r)=d+1 by omega] at out
  · have cov : Covered x i (d+1) :=
      ⟨d-8,by omega,fun k hk => pulse _ (by omega) (by omega)⟩
    have out := latch _ cov (t-(d+1)) (fun k hk => tail _ (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega : d+1 ≤ t)] at out
    rw [out,show delay (d-r)=1 by unfold delay; split; omega; split; omega; split <;> omega]
    simp [show 0 < t-(d+1) ↔ d+1+1 ≤ t by omega]

private theorem boundary {v : Bool} (first : run x s i = v)
    (st : s ≤ t) (last : run x t i = !v) :
    ∃ u, s ≤ u ∧ u < t ∧ run x u i = v ∧ ∀ j, u < j → j ≤ t → run x j i = !v := by
  have ne : ∀ j, run x j i = v → run x j i = !v → False := by
    intro j h k
    rw [h] at k
    cases v <;> contradiction
  induction t with
  | zero =>
    obtain rfl : s=0 := by omega
    exact False.elim (ne _ first last)
  | succ t ih =>
    have far : s ≤ t := by
      by_cases eq : s=t+1
      · subst s; exact False.elim (ne _ first last)
      omega
    by_cases good : run x t i = v
    · refine ⟨t,far,by omega,good,?_⟩
      intro j hj hk
      rwa [show j=t+1 by omega]
    have flip : run x t i = !v := by
      cases a : run x t i <;> cases v <;> simp_all
    obtain ⟨u,lo,hi,hit,h⟩ := ih far flip
    refine ⟨u,lo,by omega,hit,?_⟩
    intro j hj hk
    by_cases eq : j=t+1
    · rwa [eq]
    exact h _ hj (by omega)

/-- A temporal zero-run of length one through thirty. -/
def ShortGap (x : Row) (i : Int) (u n : Nat) :=
  1 ≤ n ∧ n ≤ 30 ∧ run x u i = true ∧
  (∀ k < n, run x (u+1+k) i = false) ∧ run x (u+1+n) i = true

private theorem repeat_low {a : Int} {T p : Nat} (e : Edge x a)
    (hp : 0 < p) (rep : Repeats x i T p) (n : Nat) :
    ∃ s ≥ n, run x s i = false := by
  obtain ⟨s,k,late,h⟩ := short_runs e hp rep n
  exact ⟨s,late,h.2.2.1⟩

/-- Eventual periodicity also requires arbitrarily late short zero-runs.
Neither the period nor the preperiod is bounded in the hypothesis. -/
theorem short_gaps {A : Int} {T p : Nat} (edge : Edge x A) (hp : 0 < p)
    (rep : Repeats x i T p) (B : Nat) : ∃ u n, B ≤ u ∧ ShortGap x i u n := by
  obtain ⟨r₀,hr₀,h₀⟩ := later_high edge i (B+T+15+(A-i).toNat)
  obtain ⟨s₀,hs₀,k₀⟩ := repeat_low edge hp rep (r₀+1)
  obtain ⟨r₁,hr₁,h₁⟩ := later_high edge i (s₀+1)
  obtain ⟨s₁,hs₁,k₁⟩ := repeat_low edge hp rep (r₁+1)
  obtain ⟨r₂,hr₂,h₂⟩ := later_high edge i (s₁+1)
  obtain ⟨t,ht,_,breaks⟩ := conflict edge hp rep r₂ (by omega) (by omega)
  obtain ⟨low,ne⟩ := leak rep (by omega) breaks
  obtain ⟨d,hd,dt,dd,tail⟩ := boundary h₂ ht low
  obtain ⟨r,hr,rd,rr,pulse⟩ := boundary (t:=d) k₁ (by omega) dd
  obtain ⟨c,hc,cr,cc,gap⟩ := boundary (t:=r) h₁ (by omega) rr
  obtain ⟨a,ha,ac,aa,prev⟩ := boundary (t:=c) k₀ (by omega) cc
  obtain ⟨e,he,ea,ee,before⟩ := boundary (t:=a) h₀ (by omega) aa
  by_cases small : a-e ≤ 30
  · refine ⟨e,a-e,by omega,by omega,small,ee,?_,?_⟩
    · intro k hk
      exact before _ (by omega) (by omega)
    · exact prev _ (by omega) (by omega)
  by_cases small2 : r-c ≤ 30
  · refine ⟨c,r-c,by omega,by omega,small2,cc,?_,?_⟩
    · intro k hk
      exact gap _ (by omega) (by omega)
    · exact pulse _ (by omega) (by omega)
  exfalso
  apply ne
  have eq (y : Row) (same : ∀ j ≥ T, run y j i = run x j i) :
      run y t (i+1) = decide (d+1+delay (d-r) ≤ t) := by
    apply predict (a:=a) (c:=c) (by omega) ac (by omega) rd dt
    · intro u hu hv; rw [same _ (by omega)]; exact before _ (by omega) hv
    · intro u hu hv; rw [same _ (by omega)]; exact prev _ hu hv
    · intro u hu hv; rw [same _ (by omega)]; exact gap _ hu hv
    · intro u hu hv; rw [same _ (by omega)]; exact pulse _ hu hv
    · intro u hu hv; rw [same _ (by omega)]; exact tail _ hu hv
  rw [Nat.add_comm t p,run_add,eq (run x p) (by
    intro j hj; rw [← run_add,Nat.add_comm,rep _ hj]),eq x (by intros; rfl)]

theorem center_gap {T p : Nat} (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (B : Nat) : ∃ u n, B ≤ u ∧ ShortGap Counter.one 0 u n :=
  short_gaps single hp rep B

end Rule30.Center
