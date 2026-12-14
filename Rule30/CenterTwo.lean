import Rule30.CenterCycle
import Rule30.CenterWeight

/-!
A sparsity obstruction from a 12-cell right prefix. If every adjacent
pair of gaps between high samples contains at least 26 zeros in total,
the right neighbor's response at each subsequent low sample becomes
a function of the preceding gap length alone.
-/

namespace Rule30.Center.Two
open Masks Cycle Reverse

private def zero := zeroes 12 0
private def one := full 12 ^^^ zero

private def past (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => pre 12 false (past a n)

private def close (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 =>
    let b := close a n
    b &&& pre 12 false b

private def wait (B : Nat → Nat) : Nat → Nat
  | 0 => close (pre 12 true (B 26)) 12
  | d+1 => pre 12 true (B (26-(d+1))) &&& pre 12 false (wait B d)

private def safe (B : Nat → Nat) (a : Nat) := past (wait B (min a 26)) (26-a)

private def valid (B : Nat → Nat) :=
  wait B 0 &&& pre 12 false (wait B 0) = wait B 0

private def pattern : Nat → Nat
  | 0 => one
  | n+1 => zero &&& pre 12 false (pattern n)

private def target (a : Nat) := pattern (min a 2)
private def stage1 := safe target
private def stage2 := safe stage1
private def stage3 := safe stage2

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
private theorem init : safe stage3 26 = full 12 := by decide +kernel
private theorem checked0 : valid target := by unfold valid; decide +kernel
private theorem checked1 : valid stage1 := by unfold valid; decide +kernel
private theorem checked2 : valid stage2 := by unfold valid; decide +kernel
private theorem checked3 : valid stage3 := by unfold valid; decide +kernel
end

variable {x : Row} {i : Int} {s n a b d t : Nat} {B : Nat → Nat}

private def At (x : Row) (i : Int) (s a : Nat) := Member (run x s) i 12 a

private theorem both : At x i s (a &&& b) ↔ At x i s a ∧ At x i s b := by
  simp only [At,Member,Nat.testBit_and,Bool.and_eq_true]

private theorem pass {c : Bool} (v : At x i s (pre 12 c a)) (bit : run x s i = c) :
    At x i (s+1) a := by
  rw [← bit] at v
  exact pre_step _ _ _ _ v

private theorem past_ok (v : At x i s (past a n)) (low : Holds x i s n false) :
    At x i (s+n) a := by
  induction n generalizing s with
  | zero => exact v
  | succ n ih =>
    rw [past] at v
    have step := pass v (low 0 (by omega))
    rw [show s+(n+1)=s+1+n by omega]
    exact ih step (fun j hj => by rw [show s+1+j=s+(j+1) by omega,low _ (by omega)])

private theorem close_ok (v : At x i s (close a n)) : At x i s a := by
  induction n with
  | zero => exact v
  | succ n ih =>
    rw [close] at v
    exact ih (both.mp v).1

private def saturated (B : Nat → Nat) := ∀ j, 26 ≤ j → B j = B 26

private theorem safe_bound (B : Nat → Nat) : saturated (safe B) := by
  intro j hj
  rw [safe,safe,show min j 26=26 by omega,show 26-j=0 by omega]
  rfl

/-- At `wait B d`, an additional d low inputs bring the gap up to
26. At that point it may be extended arbitrarily. -/
private theorem wait_ok (check : valid B) (sat : saturated B)
    (v : At x i s (wait B d)) (small : d ≤ 26)
    (low : Holds x i s n false) (rise : run x (s+n) i = true) :
    At x i (s+n+1) (B (26-d+n)) := by
  induction n generalizing s d with
  | zero =>
    cases d with
    | zero =>
      rw [wait] at v
      exact pass (close_ok v) rise
    | succ d =>
      rw [wait] at v
      exact pass (both.mp v).1 rise
  | succ n ih =>
    have l : run x s i = false := low 0 (by omega)
    have l' : Holds x i (s+1) n false := by
      intro j hj
      rw [show s+1+j=s+(j+1) by omega,low _ (by omega)]
    rw [show s+(n+1)=s+1+n by omega] at rise ⊢
    cases d with
    | zero =>
      have ready : At x i s (wait B 0 &&& pre 12 false (wait B 0)) := by
        rw [show wait B 0 &&& pre 12 false (wait B 0) = wait B 0 from check]
        exact v
      have next := ih (pass (both.mp ready).2 l) (by omega) l' rise
      rwa [sat _ (by omega),← sat (26-0+n) (by omega)]
    | succ d =>
      rw [wait] at v
      rw [show 26-(d+1)+(n+1)=26-d+n by omega]
      exact ih (pass (both.mp v).2 l) (by omega) l' rise

private theorem safe_ok (check : valid B) (sat : saturated B)
    (v : At x i s (safe B a)) (space : 26 ≤ a+b)
    (low : Holds x i s b false) (rise : run x (s+b) i = true) :
    At x i (s+b+1) (B b) := by
  unfold safe at v
  have ready := past_ok v (fun j hj => low _ (by omega))
  have eq : s+(26-a)+(b-(26-a))=s+b := by omega
  have next := wait_ok (n:=b-(26-a)) check sat ready (by omega) (by
    intro j hj
    rw [Nat.add_assoc,low _ (by omega)]) (by rwa [eq])
  rwa [eq,show 26-min a 26+(b-(26-a))=b by omega] at next

private theorem predict (v : At x i s (pattern n))
    (low : Holds x i s b false) : run x (s+b) (i+1) = decide (n≤b) := by
  induction n generalizing s b with
  | zero =>
    have hit : run x s (i+1) = true := by
      rw [pattern,At,Member,one,zero,Nat.testBit_xor,full_bit,
        decide_eq_true (short _ _ _), zeroes_bit (by decide) (short _ _ _),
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
    cases b with
    | zero =>
      rw [zero,At,Member,zeroes_bit (by decide) (short _ _ _),word_bit _ _ (by decide)] at off
      simpa using off
    | succ b =>
      rw [show s+(b+1)=s+1+b by omega,decide_eq_decide.mpr Nat.succ_le_succ_iff]
      apply ih (s:=s+1) (pass advance (low 0 (by omega)))
      intro j hj
      rw [show s+1+j=s+(j+1) by omega,low _ (by omega)]

private structure Gap (x : Row) (i : Int) (a b : Nat) : Prop where
  lt : a < b
  on : run x a i = true
  endOn : run x b i = true
  off : ∀ j, a < j → j < b → run x j i = false

private theorem Gap.change {y : Row} {T : Nat} (g : Gap x i a b)
    (eq : ∀ j, T ≤ j → run y j i = run x j i) (late : T ≤ a) : Gap y i a b := by
  have ab := g.lt
  refine ⟨ab,(eq a late).trans g.on,(eq b (by omega)).trans g.endOn,?_⟩
  exact fun j lo hi => (eq j (by omega)).trans (g.off j lo hi)

private theorem Gap.advance (g : Gap x i a b) (check : valid B) (sat : saturated B)
    (v : At x i (a+1) (safe B d)) (space : 26 ≤ d+(b-(a+1))) :
    At x i (b+1) (B (b-(a+1))) := by
  have lt := g.lt
  have h := safe_ok check sat v space
      (fun j hj => g.off _ (by omega) (by omega))
      (by rw [Nat.add_sub_of_le lt,g.endOn])
  rwa [Nat.add_sub_of_le lt] at h

/-- After four suitably separated gaps, the delay is the previous
gap length truncated at two. -/
private theorem report {c e : Nat}
    (ab : Gap x i a b) (bc : Gap x i b c) (cd : Gap x i c d) (de : Gap x i d e)
    (ac : a+28 ≤ c) (bd : b+28 ≤ d) (ce : c+28 ≤ e)
    (time : e < t) (tail : ∀ j, e < j → j < t → run x j i = false) :
    run x t (i+1) = decide (min (e-(d+1)) 2 ≤ t-(e+1)) := by
  have initState : At x i (a+1) (safe stage3 26) := by
    rw [init,At,Member,full_bit,decide_eq_true (short _ _ _)]
  have tick1 := ab.advance checked3 (safe_bound _) initState (by omega)
  have tick2 := bc.advance checked2 (safe_bound _) tick1 (by omega)
  have tick3 := cd.advance checked1 (safe_bound _) tick2 (by omega)
  have tick4 := de.advance checked0 (by
    intro j hj
    rw [target,target,show min j 2=2 by omega];rfl) tick3 (by omega)
  have h := predict (n:=min (e-(d+1)) 2) (b:=t-(e+1)) tick4
    (fun j hj => tail _ (by omega) (by omega))
  rwa [Nat.add_sub_of_le time] at h

private theorem last_before (start : run x b i = true) (later : b < t) :
    ∃ u, b ≤ u ∧ u < t ∧ run x u i = true ∧
      ∀ j, u < j → j < t → run x j i = false := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases hit : run x t i with
    | true => exact ⟨t,by omega,by omega,hit,by intros;omega⟩
    | false =>
      have lt : b < t := by
        by_cases eq : b=t
        · rw [eq,hit] at start
          contradiction
        omega
      obtain ⟨u,lo,hi,on,after⟩ := ih lt
      refine ⟨u,lo,by omega,on,?_⟩
      intro j l r
      by_cases eq : j=t
      · rwa [eq]
      exact after _ l (by omega)

private theorem previous (start : run x b i = true) (later : b < t)
    (last : run x t i = true) : ∃ u, b ≤ u ∧ Gap x i u t := by
  obtain ⟨u,lo,hi,on,off⟩ := last_before start later
  exact ⟨u,lo,hi,on,last,off⟩

/-- In every proposed periodic tail there are arbitrarily late triples
of distinct high samples inside a window of 28 consecutive ticks. -/
theorem triples {z : Int} {T p : Nat} (edge : Edge x z) (hp : 0 < p)
    (rep : Repeats x i T p) (N : Nat) :
    ∃ a b c, N ≤ a ∧ a < b ∧ b < c ∧ c < a+28 ∧ run x a i = true ∧
      run x b i = true ∧ run x c i = true := by
  apply Classical.byContradiction
  intro none
  obtain ⟨v₀,l₀,h₀⟩ := later_high edge i (N+T+(z-i).toNat)
  obtain ⟨v₁,l₁,h₁⟩ := later_high edge i (v₀+1)
  obtain ⟨v₂,l₂,h₂⟩ := later_high edge i (v₁+1)
  obtain ⟨v₃,l₃,h₃⟩ := later_high edge i (v₂+1)
  obtain ⟨v₄,l₄,h₄⟩ := later_high edge i (v₃+1)
  obtain ⟨t,late,_,fail⟩ := conflict edge hp rep v₄ (by omega) (by omega)
  obtain ⟨low,bad⟩ := leak rep (by omega) fail
  obtain ⟨e,le,et,onE,tail⟩ := last_before h₄ (show v₄ < t+1 by omega)
  have early : e < t := by
    by_cases eq : e=t
    · rw [eq,low] at onE
      contradiction
    omega
  obtain ⟨d,ld,de⟩ := previous h₃ (by omega : v₃ < e) onE
  obtain ⟨c,lc,cd⟩ := previous h₂ (by omega : v₂ < d) de.on
  obtain ⟨b,lb,bc⟩ := previous h₁ (by omega : v₁ < c) cd.on
  obtain ⟨a,la,ab⟩ := previous h₀ (by omega : v₀ < b) bc.on
  have far {l m r : Nat} (first : N ≤ l) (lm : Gap x i l m) (mr : Gap x i m r) :
      l+28 ≤ r := by
    by_cases gap : l+28 ≤ r
    · exact gap
    exact False.elim (none ⟨l,m,r,first,lm.lt,mr.lt,by omega,lm.on,mr.on,mr.endOn⟩)
  have pred (y : Row) (eq : ∀ j, T ≤ j → run y j i = run x j i) :
      run y t (i+1) = decide (min (e-(d+1)) 2 ≤ t-(e+1)) :=
    report (ab.change eq (by omega)) (bc.change eq (by omega)) (cd.change eq (by omega))
      (de.change eq (by omega)) (far (by omega) ab bc) (far (by omega) bc cd)
      (far (by omega) cd de) early
      (fun j lo hi => (eq _ (by omega)).trans (tail _ lo (by omega)))
  apply bad
  rw [Nat.add_comm t p,run_add,pred (run x p) (by
    intro j hj
    rw [← run_add,Nat.add_comm p,rep j hj]),pred x (by intros;rfl)]

theorem at_least_three {z : Int} {T p : Nat} (edge : Edge x z)
    (length : 28 ≤ p) (rep : Repeats x i T p) :
    3 ≤ weight x i true T p := by
  obtain ⟨a,b,c,late,ab,bc,short,hA,hB,hC⟩ := triples edge (by omega) rep T
  have first := weight_of_hit (s:=a) (n:=b-a) (by omega) (by omega) hA
  have middle := weight_of_hit (s:=b) (n:=c-b) (by omega) (by omega) hB
  have last := weight_of_hit (s:=c) (n:=a+p-c) (by omega) (by omega) hC
  have left := weight_add x i true a (b-a) (c-b)
  rw [Nat.add_sub_of_le (by omega : a ≤ b),show b-a+(c-b)=c-a by omega] at left
  have right := weight_add x i true a (c-a) (a+p-c)
  rw [Nat.add_sub_of_le (by omega : a ≤ c),show c-a+(a+p-c)=p by omega,
    weight_period rep true late] at right
  omega

end Rule30.Center.Two

namespace Rule30.Center
variable {T p : Nat}

theorem center_three_in_28 (hp : 0 < p) (rep : Repeats Counter.one 0 T p) (N : Nat) :
    ∃ a b c, N ≤ a ∧ a < b ∧ b < c ∧ c < a+28 ∧ run Counter.one a 0 = true ∧
      run Counter.one b 0 = true ∧ run Counter.one c 0 = true :=
  Two.triples single hp rep N

theorem center_three_ones (length : 28 ≤ p) (rep : Repeats Counter.one 0 T p) :
    3 ≤ weight Counter.one 0 true T p :=
  Two.at_least_three single length rep

end Rule30.Center
