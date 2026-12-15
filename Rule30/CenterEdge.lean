import Rule30.CenterGap

/-!
A spatial period near an old, left-moving edge cannot continue for long.
After eight ticks the leading eight cells carry a marker which determines
two bits of the preceding row. Repeated markers propagate a putative
spatial period backward into the blank region to the left of the edge.
-/

namespace Rule30.Center
open Reverse

/-- First high site to the right of a low boundary. Only the indicated
interval is constrained, including the two blank cells before b. -/
structure Pole (x : Row) (i b : Int) : Prop where
  away : i+2 ≤ b
  high : x b = true
  low : ∀ j, i ≤ j → j < b → x j = false

def Mark (x : Row) (b : Int) := word x b 8 = 19 ∨ word x b 8 = 123

def Spatial (x : Row) (a b : Int) (p : Nat) :=
  ∀ j : Int, a ≤ j → j ≤ b → x j = x (j+p)

variable {x y : Row} {i a b : Int} {k t p n : Nat}

theorem words_equal (same : ∀ j < n, x (a+j) = y (b+j)) :
    word x a n = word y b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have h : x a = y b := by simpa using same 0 (by omega)
    rw [word,word,h,ih (a:=a+1) (b:=b+1)]
    intro j hj
    rw [show a+1+↑j = a+↑(j+1) by omega,show b+1+↑j = b+↑(j+1) by omega]
    exact same _ (by omega)

/-- Check one motion of the leading eight cells, dropping the tail. -/
private def advance (u : Nat) := ((u <<< 2) ^^^ ((u <<< 1) ||| u)) % 2^8

private theorem Pole.advance (h : Pole x i b) :
    word (step x) (b-1) 8 = Center.advance (word x b 8) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Center.advance,Nat.testBit_mod_two_pow]
  by_cases small : j<8
  · rw [decide_eq_true small,Bool.true_and,word_bit _ _ small,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
      word_bit _ _ small,word_bit _ _ (by omega),word_bit _ _ (by omega),step,localRule]
    have away := h.away
    rcases show j=0 ∨ j=1 ∨ 2≤j by omega with rfl|rfl|large
    · simp [h.low (b-1) (by omega) (by omega),h.low (b-1-1) (by omega) (by omega)]
    · simp [h.low (b-1) (by omega) (by omega)]
    · simp only [decide_eq_true large,decide_eq_true (show 1 ≤ j by omega),
        Bool.true_and,ge_iff_le]
      rw [show b-1+↑j-1 = b+↑(j-2) by omega,show b-1+↑j = b+↑(j-1) by omega,
          show b+↑(j-1)+1 = b+↑j by omega]
  · rw [← Nat.mod_eq_of_lt (short (step x) (b-1) 8),Nat.testBit_mod_two_pow]
    simp [small]

private def lead (z : Nat) : Nat → Nat
  | 0 => z
  | j+1 => advance (lead z j)

private theorem eight : ∀ z : Fin 256, z.val%2 = 1 →
    lead z.val 8 = 19 ∨ lead z.val 8 = 123 := by
  decide +kernel

/-- In increasing site order the marker is 11001000 or 11011110. -/
theorem marker (h : ∀ j ≤ 8, Pole (run x j) i (b-j)) :
    Mark (run x 8) (b-8) := by
  have along (j : Nat) (hj : j ≤ 8) :
      word (run x j) (b-j) 8 = lead (word x b 8) j := by
    induction j with
    | zero => simp [run,lead]
    | succ j ih =>
      rw [run,show b-↑(j+1)=b-↑j-1 by omega,(h _ (by omega)).advance,lead,ih (by omega)]
  have on : x b = true := by simpa [run] using (h 0 (by omega)).high
  have eq : word x b 8%2 = 1 := by rw [head,on];rfl
  have last : word (run x 8) (b-8) 8 = lead (word x b 8) 8 := by simpa using along 8 (by omega)
  rw [Mark,last]
  exact eight ⟨_,short x b 8⟩ eq

/-- Every preimage of either marker has two leading zeros. -/
theorem Mark.before (h : Mark (step x) b) :
    x (b-1) = false ∧ x b = false := by
  have check : ∀ e : Fin 4, invert 19 e.val 8 % 4 = 0 ∧
      invert 123 e.val 8 % 4 = 0 := by decide +kernel
  have rev := invert_ok x (b-1) 8
  rw [Int.sub_add_cancel] at rev
  have pair := check ⟨_,short x (b-1+↑(8:Nat)) 2⟩
  have blank : word x (b-1) 10 % 4 = 0 := by
    rw [← rev]
    rcases h with e|e
    · rw [e]; exact pair.1
    · rw [e]; exact pair.2
  rw [word,word,Int.sub_add_cancel] at blank
  cases h₀ : x (b-1) <;> cases h₁ : x b <;> simp_all only [Bool.toNat_false,
    Bool.toNat_true, and_self, and_true, true_and] <;> omega

private theorem Spatial.push (per : Spatial x a (b+↑(p*k)+7) p)
    (ab : a ≤ b) (mark : Mark x b) (d : Nat) (dk : d ≤ k+1) :
    Mark x (b+↑(p*d)) := by
  induction d with
  | zero => simpa using mark
  | succ d ih =>
    have le := Nat.mul_le_mul_left p (show d ≤ k by omega)
    have eq : word x (b+↑(p*d)) 8 = word x (b+↑(p*(d+1))) 8 := by
      apply words_equal
      intro j hj
      rw [Nat.mul_succ,show b+↑(p*d+p)+↑j = b+↑(p*d)+↑j+p by omega]
      exact per _ (by omega) (by omega)
    rw [Mark,← eq]
    exact ih (by omega)

private theorem Spatial.pull (per : Spatial (step x) a (b+↑(p*k)+7) p)
    (ab : a ≤ b) (mark : Mark (step x) b) :
    Spatial x (a-1) (b+↑(p*k)) p := by
  let c := b+↑(p*k)
  have m := (per.push ab mark k (by omega)).before
  have m' := (per.push ab mark (k+1) (by omega)).before
  rw [Nat.mul_succ,show b+↑(p*k+p)=c+p by unfold c; omega] at m'
  have h₀ : x c = x (c+p) := m.2.trans m'.2.symm
  have h₁ : x (c-1) = x (c-1+p) := by
    rw [show c-1+p = c+p-1 by omega]
    exact m.1.trans m'.1.symm
  have go (n : Nat) (stop : a-1 ≤ c-1-n) :
      x (c-1-n) = x (c-1-n+p) ∧ x (c-1-n+1) = x (c-1-n+1+p) := by
    induction n with
    | zero => simpa using And.intro h₁ h₀
    | succ n ih =>
      obtain ⟨here,next⟩ := ih (by omega)
      have eq := per (c-1-n) (by omega) (by unfold c; omega)
      rw [step,step,localRule,localRule,here,
        show c-1-↑n+↑p+1 = c-1-↑n+1+↑p by omega,next,Bool.xor_left_inj] at eq
      rw [show c-1-↑(n+1)=c-1-↑n-1 by omega,Int.sub_add_cancel,
          show c-1-↑n-1+↑p = c-1-↑n+↑p-1 by omega]
      exact ⟨eq,here⟩
  intro j hj hk
  by_cases top : j=c
  · rwa [top]
  have g := go (c-1-j).toNat (by unfold c at *; omega)
  rw [show c-1-↑(c-1-j).toNat = j by unfold c at *; omega] at g
  exact g.1

/-- Copies needed to pay for an eight-site marker on each backward step. -/
def copies (p : Nat) := if 8 ≤ p then 1 else 8

/-- The recovered interval grows one site to the left per tick,
while the pole retreats one site to the right. Half a period suffices. -/
def edgeWidth (p : Nat) := p*(copies p*((p+1)/2))+7

theorem no_spatial (hp : 0 < p)
    (path : ∀ t ≤ p+8, Pole (run x t) i (b+↑(p+8)-t)) :
    ¬ Spatial (run x (p+8)) b (b+edgeWidth p) p := by
  intro per
  let r := (p+1)/2
  have rp : r ≤ p := by unfold r; omega
  have cost : 8 ≤ p * copies p := by unfold copies; split <;> omega
  have back (n : Nat) (enough : n ≤ r) :
      Spatial (run x (p+8-n)) (b-n) (b+n+↑(p*(copies p*(r-n)))+7) p := by
    induction n with
    | zero =>
      simpa [edgeWidth,r,Int.natCast_add,Int.add_assoc] using per
    | succ n ih =>
      let u := p+8-n
      have seen : Mark (run x u) (b+n) := by
        have m := marker (x:=run x (u-8)) (i:=i) (b:=b+n+8) (by
          intro j hj
          rw [← run_add,show b+↑n+8-↑j = b+↑(p+8)-↑(u-8+j) by unfold u; omega]
          exact path _ (by unfold u; omega))
        rwa [← run_add,Nat.sub_add_cancel (show 8 ≤ u by unfold u; omega),
          Int.add_sub_cancel] at m
      have repeatNow := ih (by omega)
      have tick : p+8-n = p+8-(n+1)+1 := by omega
      unfold u at seen
      rw [tick,run] at repeatNow seen
      have smaller := repeatNow.pull (b:=b+n) (k:=copies p*(r-n)) (by omega) seen
      have loss : p*(copies p*(r-n)) = p*(copies p*(r-(n+1)))+p*copies p := by
        rw [← Nat.mul_add, ← Nat.mul_succ, show (r-(n+1)).succ = r-n by omega]
      intro j hj hk
      exact smaller j (by omega) (by omega)
  let t := p+8-r
  have base : Pole (run x t) i (b+r) := by
    have h := path t (by unfold t; omega)
    rwa [show b+↑(p+8)-↑t = b+r by unfold t; omega] at h
  have near := (path (p+8) (by omega)).away
  have eq := back r (by omega) (b+r-p) (by unfold r; omega) (by omega)
  rw [Int.sub_add_cancel,base.high] at eq
  have dark : run x t (b+r-p) = false := by
    by_cases right : i ≤ b+r-p
    · exact base.low _ right (by omega)
    apply Plan.ShortAlarm.blank (i:=i) r _ _ (by unfold r; omega) (by omega)
    intro u hu
    rw [← run_add]
    have pole := path (t+u) (by unfold t; omega)
    have := pole.away
    exact ⟨pole.low i (by omega) (by omega), pole.low (i+1) (by omega) (by omega)⟩
  exact Bool.false_ne_true (dark.symm.trans eq)

theorem Pole.back (pole : Pole (step x) i b) (zero : x i = false) (first : x (i+1) = false) :
    Pole x i (b+1) := by
  have lo := pole.away
  have all (j : Nat) (le : i+j ≤ b) : x (i+j) = false := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases z : j=0
      · simpa [z] using zero
      by_cases o : j=1
      · simpa [o] using first
      have e := pole.low (i+j-1) (by omega) (by omega)
      rw [step,localRule,Int.sub_add_cancel,show i+↑j-1-1=i+↑(j-2) by omega,
        ih _ (by omega) (by omega),show i+↑j-1=i+↑(j-1) by omega,ih _ (by omega) (by omega)] at e
      simpa using e
  have low (j : Int) (left : i ≤ j) (right : j ≤ b) : x j = false := by
    have z := all (j-i).toNat (by omega)
    rwa [show i+↑(j-i).toNat = j by omega] at z
  refine ⟨by omega,?_,fun j hj hk => low j hj (by omega)⟩
  have eq := pole.high
  rw [step,localRule,low _ (by omega) (by omega),low b (by omega) (by omega)] at eq
  simpa using eq

theorem no_spatial_after (hp : 0 < p) (old : p+8 ≤ t)
    (pole : Pole (run x t) i b)
    (quiet : ∀ u < t, run x u i = false ∧ run x u (i+1) = false) :
    ¬ Spatial (run x t) b (b+edgeWidth p) p := by
  have path (d : Nat) (hd : d ≤ t) : Pole (run x (t-d)) i (b+d) := by
    induction d with
    | zero => simpa using pole
    | succ d ih =>
      have h := ih (by omega)
      rw [show t-d = t-(d+1)+1 by omega,run] at h
      rw [show b+↑(d+1)=b+↑d+1 by omega]
      exact h.back (quiet _ (by omega)).1 (quiet _ (by omega)).2
  have bad := no_spatial (x:=run x (t-(p+8))) (b:=b) (i:=i) hp (by
    intro u hu
    rw [← run_add,show t-(p+8)+u=t-(p+8-u) by omega,
      show b+↑(p+8)-↑u=b+↑(p+8-u) by omega]
    exact path _ (by omega))
  rwa [← run_add,Nat.sub_add_cancel old] at bad

/-- Applies to every finite nonempty seed at its actual leftmost cell. -/
theorem Edge.no_spatial (edge : Edge x a) (hp : 0 < p) (old : p+8 ≤ t) :
    ¬ Spatial (run x t) (a-t) (a-t+edgeWidth p) p := by
  apply no_spatial_after (i:=a-t-2) hp old
  · exact ⟨by omega,(edge.after t).1,fun j _ hj => (edge.after t).2 _ hj⟩
  · intro u hu
    exact ⟨(edge.after u).2 _ (by omega),(edge.after u).2 _ (by omega)⟩


theorem Spatial.inside (h : Spatial x a b p)
    (t : Nat) (j : Int) (left : a+t ≤ j) (right : j+t ≤ b) :
    run x t j = run x t (j+p) := by
  induction t generalizing j with
  | zero => exact h j (by omega) (by omega)
  | succ t ih =>
    rw [run,step,step,ih (j-1) (by omega) (by omega),ih j (by omega) (by omega),
      ih (j+1) (by omega) (by omega),show j-1+↑p=j+↑p-1 by omega,
      show j+1+↑p=j+↑p+1 by omega]

/-- Given the next 2t input bits, one output bit after t ticks
recovers the next unknown bit on the left. -/
theorem recover_bit (h : Spatial x (a+1) (a+2*t) p)
    (out : run x t (a+t) = run x t (a+t+p)) : x a = x (a+p) := by
  induction t with
  | zero => simpa [run] using out
  | succ t ih =>
    apply ih (fun j hj hk => h _ hj (by omega))
    rw [run,step,step,localRule,localRule,
      h.inside t (a+↑(t+1)) (by omega) (by omega),
      h.inside t (a+↑(t+1)+1) (by omega) (by omega),
      show a+↑(t+1)+1+↑p = a+↑(t+1)+↑p+1 by omega,Bool.xor_left_inj,
      show a+↑(t+1)-1 = a+↑t by omega,show a+↑(t+1)+↑p-1=a+↑t+↑p by omega] at out
    exact out

/-- If a long interval has gone blank, most of its earlier row
already had a short spatial period. Only the leftmost site of a
light cone has to be inverted at each stage. -/
theorem blank_period (ab : a ≤ b)
    (off : ∀ j : Int, a+t ≤ j → j ≤ b+↑(2^(2*t):Nat)+t → run x t j = false) :
    ∃ p : Nat, 0 < p ∧ p ≤ 2^(2*t) ∧ Spatial x a b p := by
  obtain ⟨d,e,de,em,eq⟩ := Cascade.duplicate (2^(2*t))
    (fun k => word x (b+1+k) (2*t)) (fun k => short _ _ _)
  let p := e-d
  let c := b+d
  have init : Spatial x (c+1) (c+2*t) p := by
    intro j lo hi
    let v := (j-(c+1)).toNat
    have sm : v < 2*t := by unfold v; omega
    have h := congrArg (fun u : Nat => u.testBit v) eq
    change (word x (b+1+d) (2*t)).testBit v = (word x (b+1+e) (2*t)).testBit v at h
    rw [word_bit _ _ sm,word_bit _ _ sm,
      show b+1+↑d+↑v=j by unfold v c; omega,
      show b+1+↑e+↑v=j+↑p by unfold v c p; omega] at h
    exact h
  have prev (u : Nat) (enough : a ≤ c+1-u) : Spatial x (c+1-u) (c+2*t) p := by
    induction u with
    | zero => simpa using init
    | succ u ih =>
      have older := ih (by omega)
      intro j lo hi
      by_cases inside : c+1-u ≤ j
      · exact older _ inside hi
      apply recover_bit (t:=t) (fun k hk hv => older _ (by omega) (by omega))
      rw [off _ (by omega) (by unfold c p at *; omega),
          off _ (by omega) (by unfold c p at *; omega)]
  refine ⟨p,by unfold p; omega,by unfold p; omega,?_⟩
  intro j lo hi
  exact prev (c+1-a).toNat (by unfold c; omega) j (by unfold c; omega) (by unfold c; omega)

end Rule30.Center
