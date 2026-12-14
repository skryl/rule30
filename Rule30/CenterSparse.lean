import Rule30.CenterCycle

/-!
Short gaps in an eventually periodic trace. The proof checks four
transitions on sets of 14-cell prefixes. It allows arbitrary lengths
of the pulses and gaps, with no bound on either period or transient.
-/
namespace Rule30.Center.Sparse
open Masks Cycle Reverse

def initial := full 14

def exceptWords (xs : List Nat) :=
  initial ^^^ xs.foldl (fun a i => a ||| (1 <<< i)) 0

def second := exceptWords [0,2048,7168,8192,15360]
def third := exceptWords [2048,7168,15360]

def zero := zeroes 14 0
def one := initial ^^^ zero
def long := zero &&& (initial ^^^ zeroes 14 1)

/-- The right neighbor begins low and rises after d steps of low input. -/
def pattern : Nat → Nat
  | 0 => one
  | d+1 => zero &&& pre 14 false (pattern d)

def desired (b : Nat) := pattern (delay b)

def past (c : Bool) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => pre 14 c (past c a n)

/-- Prefixes safe for every short pulse up to length b. -/
def allPulses (B : Nat → Nat) : Nat → Nat
  | 0 => initial
  | b+1 => allPulses B b &&& past true (B (b+1)) (b+1)

def closure (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 =>
    let r := closure a n
    r &&& pre 14 false r

def included (a b : Nat) : Bool := (a &&& b) == a

def valid (a : Nat) (B : Nat → Nat) (k : Nat) :=
  let u := closure (allPulses B 8) k
  included a (past false u 17) && included u (pre 14 false u) && included long (B 9)

/-- A rank drops if the subsequent latency departs from the prescribed
response. The exceptional latency in a rank is used for pulses of three. -/
def latency (r b : Nat) := if b=3 then r else delay b
def target (upper lower r b : Nat) := upper &&& (lower ||| pattern (latency r b))
def first := past false (allPulses desired 8) 17

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem rank0 : valid first (target first 0 4) 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem rank1 : valid second (target second first 3) 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem rank2 : valid third (target third second 10) 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem rank3 : valid initial (target initial third 10) 16 = true := by decide +kernel

variable {x : Row} {i : Int} {s n b a k m t : Nat} {B : Nat → Nat} {c : Bool}

def At (x : Row) (i : Int) (s a : Nat) := Member (run x s) i 14 a

private theorem pass (h : included a b = true) (v : At x i s a) : At x i s b := by
  rw [included,beq_iff_eq] at h
  have inBoth : At x i s (a &&& b) := by rwa [h]
  rw [At,Member,Nat.testBit_and,Bool.and_eq_true] at inBoth
  exact inBoth.2

private theorem both : At x i s (a &&& b) ↔ At x i s a ∧ At x i s b := by
  simp only [At,Member,Nat.testBit_and,Bool.and_eq_true]

private theorem back (v : At x i s (past c a n)) (inputs : Holds x i s n c) :
    At x i (s+n) a := by
  induction n generalizing s with
  | zero => exact v
  | succ n ih =>
    rw [past] at v
    have e : run x s i = c := inputs 0 (by omega)
    have step : At x i (s+1) (past c a n) :=
      pre_step (run x s) i 14 (past c a n) (by rw [e]; exact v)
    rw [show s+(n+1) = s+1+n by omega]
    apply ih step
    intro j hj
    rw [show s+1+j=s+(j+1) by omega,inputs _ (by omega)]

private theorem keep (good : included a (pre 14 false a) = true)
    (v : At x i s a) (inputs : Holds x i s n false) :
    At x i (s+n) a := by
  induction n with
  | zero => exact v
  | succ n ih =>
    have z := pass good (ih (fun j hj => inputs j (by omega)))
    rw [← inputs n (by omega)] at z
    rw [← Nat.add_assoc]
    exact pre_step _ _ _ _ z

private theorem useClosure (v : At x i s (closure a n)) : At x i s a := by
  induction n with
  | zero => exact v
  | succ n ih =>
    rw [closure] at v
    exact ih (both.mp v).1

private theorem usePulse (v : At x i s (allPulses B n)) (pos : 0 < b) (le : b ≤ n) :
    At x i s (past true (B b) b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allPulses] at v
    by_cases eq : b=n+1
    · rw [eq]
      exact (both.mp v).2
    exact ih (both.mp v).1 (by omega)

private theorem long_hit (pin : run x s (i+1) = false ∧ run x s (i+2) = true) :
    At x i s long := by
  rw [At,Member,long,zero,initial,Nat.testBit_and,Nat.testBit_xor,full_bit,
    decide_eq_true (short _ _ _), zeroes_bit (by decide) (short _ _ _),
    zeroes_bit (by decide) (short _ _ _),word_bit _ _ (by decide),word_bit _ _ (by decide)]
  simp [pin,Int.add_assoc]

theorem transition (cert : valid a B k = true) (tail : ∀ b, 9 ≤ b → B b = B 9)
    (v : At x i s a) (pos : 0 < b) (room : 17 ≤ n)
    (low : Holds x i s n false) (high : Holds x i (s+n) b true) :
    At x i (s+n+b) (B b) := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at cert
  by_cases small : b ≤ 8
  · have ready := back (pass cert.1.1 v)
      (fun k hk => low k (Nat.lt_of_lt_of_le hk room))
    have rest : Holds x i (s+17) (n-17) false := by
      intro j hj
      rw [Nat.add_assoc,low _ (by omega)]
    have loop := keep cert.1.2 ready rest
    rw [show s+17+(n-17) = s+n by omega] at loop
    exact back (usePulse (useClosure loop) pos small) high
  · have hit := reset (x:=x) (i:=i) (s+n+b-9) (by
      intro j hj
      rw [show s+n+b-9+j = s+n+(b-9+j) by omega]
      exact high _ (by omega))
    rw [Nat.sub_add_cancel (show 9 ≤ s+n+b by omega)] at hit
    rw [tail _ (by omega)]
    exact pass cert.2 (long_hit hit)

theorem predict (v : At x i s (pattern n))
    (low : Holds x i s k false) : run x (s+k) (i+1) = decide (n≤k) := by
  induction n generalizing s k with
  | zero =>
    have hit : run x s (i+1) = true := by
      rw [pattern,At,Member,one,initial,zero,Nat.testBit_xor,full_bit,
        decide_eq_true (short _ _ _),zeroes_bit (by decide) (short _ _ _),
        word_bit _ _ (by decide)] at v
      simpa using v
    rw [decide_eq_true (by omega)]
    apply stays hit (by omega)
    intro u hu hv
    have h := low (u-s) (by omega)
    rwa [Nat.add_sub_of_le hu] at h
  | succ n ih =>
    rw [pattern,both] at v
    obtain ⟨off,advance⟩ := v
    cases k with
    | zero =>
      rw [zero,At,Member,zeroes_bit (by decide) (short _ _ _),word_bit _ _ (by decide)] at off
      simpa using off
    | succ k =>
      have z : run x s i = false := low 0 (by omega)
      rw [← z] at advance
      rw [show s+(k+1)=s+1+k by omega,decide_eq_decide.mpr Nat.succ_le_succ_iff]
      apply ih (s:=s+1) (pre_step (run x s) i 14 (pattern n) advance)
      intro j hj
      rw [show s+1+j=s+(j+1) by omega,low _ (by omega)]

variable {r u d v p T L : Nat} {z : Int}

def Fall (x : Row) (i : Int) (s : Nat) :=
  0 < s ∧ run x (s-1) i = true ∧ run x s i = false

def Spread (x : Row) (i : Int) (L : Nat) :=
  ∀ u n, L ≤ u → ShortGap x i u n → 17 ≤ n

def Mature (x : Row) (i : Int) (a : Nat) :=
  ∃ t, ∀ s ≥ t, Fall x i s → At x i s a

private theorem last {c : Bool} (h : run x r i = c)
    (le : r ≤ t) (endBit : run x t i = !c) :
    ∃ u, r ≤ u ∧ u < t ∧ run x u i = c ∧
      ∀ v, u < v → v ≤ t → run x v i = !c := by
  have ne : ∀ j, run x j i = c → run x j i = !c → False := by
    intro j yes no
    rw [yes] at no
    cases c <;> contradiction
  induction t with
  | zero =>
    obtain rfl : r=0 := by omega
    exact False.elim (ne _ h endBit)
  | succ t ih =>
    have lt : r ≤ t := by
      by_cases eq : r=t+1
      · subst r; exact False.elim (ne _ h endBit)
      omega
    by_cases yes : run x t i = c
    · refine ⟨t,lt,by omega,yes,?_⟩
      intro v lo hi
      rwa [show v=t+1 by omega]
    have no : run x t i = !c := by cases c <;> simp_all
    obtain ⟨u,lo,hi,on,rest⟩ := ih lt no
    refine ⟨u,lo,by omega,on,?_⟩
    intro v a b
    by_cases eq : v=t+1
    · rwa [eq]
    exact rest _ a (by omega)

private theorem next_fall (cert : valid a B k = true) (endCase : ∀ b, 9 ≤ b → B b = B 9)
    (start : At x i (u+1) a) (sep : Spread x i L)
    (lo : L ≤ u) (uv : u < v) (vd : v < d) (first : run x u i = true)
    (low : ∀ j, u < j → j ≤ v → run x j i = false)
    (high : ∀ j, v < j → j ≤ d → run x j i = true) :
    At x i (d+1) (B (d-v)) := by
  have gap : 17 ≤ v-u := by
    by_cases large : v-u > 30
    · omega
    apply sep u _ lo
    refine ⟨by omega,by omega,first,?_,?_⟩
    · intro j hj
      exact low _ (by omega) (by omega)
    · exact high _ (by omega) (by omega)
  have endPulse := transition (b:=d-v) cert endCase start (by omega) gap
    (fun j hj => low _ (by omega) (by omega))
    (fun j hj => high _ (by omega) (by omega))
  rwa [show u+1+(v-u)+(d-v)=d+1 by omega] at endPulse

def Missing (x : Row) (i : Int) (L a : Nat) :=
  ∀ s, L < s → Fall x i s → ¬At x i s a

variable {upper lower count latency3 : Nat}

private theorem tailTarget (b : Nat) (hb : 9 ≤ b) :
    target upper lower latency3 b = target upper lower latency3 9 := by
  have e : delay b = delay 9 := by
    unfold delay
    simp [show b≠1 by omega,show b≠2 by omega,show b≠3 by omega,show b≠4 by omega]
  rw [target,target,latency,latency,if_neg (by omega),if_neg (by decide),e]

private theorem keep_upper (cert : valid upper (target upper lower latency3) count = true)
    (sep : Spread x i L) (late : L < s) (fall : Fall x i s) (inSet : At x i s upper) :
    Mature x i upper := by
  refine ⟨s,?_⟩
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro sf hit
    by_cases eq : s=f
    · rwa [← eq]
    obtain ⟨v,sv,vf,v0,high⟩ := last fall.2.2 (show s ≤ f-1 by omega) hit.2.1
    obtain ⟨u,su,uv,u1,low⟩ := last fall.2.1 (show s-1 ≤ v by omega) v0
    have old : Fall x i (u+1) := ⟨by omega,by simpa using u1,low _ (by omega) (by omega)⟩
    have seed := ih (u+1) (by omega) (by omega) old
    have next := next_fall cert tailTarget seed sep (by omega) uv vf u1 low high
    rw [Nat.sub_add_cancel hit.1,target,both] at next
    exact next.1

private theorem exclude_rank (edge : Edge x z) (hp : 0 < p) (rep : Repeats x i T p)
    (sep : Spread x i L) (cert : valid upper (target upper lower latency3) count = true)
    (prior : Missing x i L lower) : Missing x i L upper := by
  intro f lateF fallF inSet
  obtain ⟨t0,good⟩ := keep_upper cert sep lateF fallF inSet
  obtain ⟨r,late,h⟩ := later_high edge i (t0+L+T+(z-i).toNat)
  obtain ⟨s,_,rs,short⟩ := short_runs edge hp rep (r+1)
  have zero := short.2.2.1
  obtain ⟨r',sr,on⟩ := later_high edge i (s+1)
  obtain ⟨t,rt,_,mismatch⟩ := conflict edge hp rep r' (by omega) (by omega)
  obtain ⟨off,ne⟩ := leak rep (by omega) mismatch
  obtain ⟨d,rd,dt,d1,tail⟩ := last on rt off
  obtain ⟨v,sv,vd,v0,high⟩ := last zero (show s ≤ d by omega) d1
  obtain ⟨u,ru,uv,u1,low⟩ := last h (show r ≤ v by omega) v0
  have output (e : Nat) (same : ∀ j ≥ r, run x (j+e) i = run x j i) :
      run x (t+e) (i+1) = decide (latency latency3 (d-v) ≤ t-(d+1)) := by
    have first : run x (u+e) i = true := (same _ ru).trans u1
    have gap (j : Nat) (lo : u+e < j) (hi : j ≤ v+e) : run x j i = false := by
      have eq := same (j-e) (by omega)
      rw [Nat.sub_add_cancel (by omega : e ≤ j)] at eq
      exact eq.trans (low _ (by omega) (by omega))
    have pulse (j : Nat) (lo : v+e < j) (hi : j ≤ d+e) : run x j i = true := by
      have eq := same (j-e) (by omega)
      rw [Nat.sub_add_cancel (by omega : e ≤ j)] at eq
      exact eq.trans (high _ (by omega) (by omega))
    have fall : Fall x i (u+e+1) := ⟨by omega,by simpa using first,gap _ (by omega) (by omega)⟩
    have hit := next_fall cert tailTarget (good _ (by omega) fall)
      sep (by omega) (show u+e < v+e by omega) (show v+e < d+e by omega) first gap pulse
    rw [target,both,show d+e-(v+e)=d-v by omega] at hit
    have seen := hit.2
    have latest : Fall x i (d+e+1) := by
      refine ⟨by omega,?_,?_⟩
      · rw [Nat.add_sub_cancel,same _ (by omega),d1]
      · rw [show d+e+1=d+1+e by omega,same _ (by omega)]
        exact tail _ (by omega) (by omega)
    have absent := prior (d+e+1) (by omega) latest
    have predicted : At x i (d+e+1) (pattern (latency latency3 (d-v))) := by
      rw [At,Member,Nat.testBit_or,Bool.or_eq_true] at seen
      exact seen.resolve_left absent
    have ans := predict (k:=t-(d+1)) predicted (by
      intro j hj
      rw [show d+e+1+j = d+1+j+e by omega,same _ (by omega)]
      exact tail _ (by omega) (by omega))
    rwa [show d+e+1+(t-(d+1))=t+e by omega] at ans
  exact ne ((output p (fun j hj => rep _ (by omega))).trans
    (output 0 (fun _ _ => rfl)).symm)

theorem short_gap (edge : Edge x z) (hp : 0 < p) (rep : Repeats x i T p)
    (L : Nat) : ∃ u n, L ≤ u ∧ n ≤ 16 ∧ ShortGap x i u n := by
  apply Classical.byContradiction
  intro absent
  have sep : Spread x i L := by
    intro u n lo gap
    by_cases small : n ≤ 16
    · exact False.elim (absent ⟨u,n,lo,small,gap⟩)
    omega
  have none : Missing x i L 0 := by
    intro s _ _ h
    simp [At,Member] at h
  have a := exclude_rank edge hp rep sep rank0 none
  have b := exclude_rank edge hp rep sep rank1 a
  have c := exclude_rank edge hp rep sep rank2 b
  have all := exclude_rank edge hp rep sep rank3 c
  obtain ⟨s,_,late,h⟩ := short_runs edge hp rep (L+1)
  obtain ⟨len,_,_,pulse,lastBit⟩ := h
  have lit := pulse 0 (by omega)
  obtain ⟨u,su,_,on,off⟩ := last lit (by omega) lastBit
  apply all (u+1) (by omega) ⟨by omega,by simpa using on,off _ (by omega) (by omega)⟩
  rw [At,Member,initial,full_bit,decide_eq_true (short _ _ _)]

end Rule30.Center.Sparse

namespace Rule30.Center

theorem center_gap16 {T p : Nat} (hp : 0 < p) (rep : Repeats Counter.one 0 T p)
    (L : Nat) : ∃ u n, L ≤ u ∧ n ≤ 16 ∧ ShortGap Counter.one 0 u n :=
  Sparse.short_gap single hp rep L

end Rule30.Center
