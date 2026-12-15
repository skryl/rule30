import Rule30.DoubleLiveDetector

/-!
A train with at most k commands occupies a finite patch against
alternating background on the left. One backward tick can spoil
at most four further cells. The bound and the background are
independent of the data values and of the right word.
-/
namespace Rule30.Double.Live

def Ends (b : Train) (k : Nat) := ∀ n, k≤n → b n=false

private theorem one_step (a : Train) (t u : Nat) (l : 2≤u)
    (prev : ∀ i, u≤i → west a i (t+1)=decide (i%2=0))
    (i : Nat) (hi : u+4≤i) : west a i t=decide (i%2=0) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+5 := ⟨i-5,by omega⟩
  have z (k : Nat) :
      west a (k+2) t=(west a (k+1) (t+1) ^^ (west a (k+1) t || west a k t)) := by
    rw [west]
  rw [z (j+3),z (j+2),z (j+1),z j,prev _ (by omega),prev _ (by omega),
    prev _ (by omega),prev _ (by omega)]
  by_cases e : j%2=0
  · rw [decide_eq_true (show (j+4)%2=0 by omega),decide_eq_false (show ¬(j+3)%2=0 by omega),
      decide_eq_true (show (j+2)%2=0 by omega),decide_eq_false (show ¬(j+1)%2=0 by omega),
      decide_eq_false (show ¬(j+5)%2=0 by omega)]
    cases west a (j+1) t <;> cases west a j t <;> rfl
  rw [decide_eq_false (show ¬(j+4)%2=0 by omega),decide_eq_true (show (j+3)%2=0 by omega),
    decide_eq_false (show ¬(j+2)%2=0 by omega),decide_eq_true (show (j+1)%2=0 by omega),
    decide_eq_true (show (j+5)%2=0 by omega)]
  cases west a (j+1) t <;> cases west a j t <;> rfl

theorem alternating (a : Train) (d t : Nat) (quiet : ∀ j, t+d≤j → a j=true)
    (i : Nat) (l : 2+4*d≤i) : west a i t=decide (i%2=0) := by
  induction d generalizing t i with
  | zero =>
    rw [west_gap _ _ _ (by omega) (fun k _ _ => quiet _ (by omega)),quiet _ (by omega)]
    by_cases e : i%2=0
    · rw [decide_eq_true e,decide_eq_false (show ¬i%2=1 by omega)];rfl
    rw [decide_eq_false e,decide_eq_true (show i%2=1 by omega)];rfl
  | succ d ih =>
    apply one_step a t (2+4*d) (by omega) _ i (by omega)
    exact fun j hj => ih (t+1) (fun k hk => quiet k (by omega)) j hj

variable {b c : Train} {k : Nat}

theorem Ends.quiet (hb : Ends b k) (hc : Ends c k) (t : Nat) (l : 64*k≤t) :
    level b c t=true := by simp [level,hb (t/64) (by omega),hc (t/64) (by omega)]

theorem Fits.left {x : Row} (h : Fits x b c) (hb : Ends b k) (hc : Ends c k)
    (i : Nat) (l : 2+256*k≤i) : x (-↑i)=decide (i%2=0) := by
  rw [h]
  exact alternating _ (64*k) 0 (fun j hj => hb.quiet hc j (by omega)) i (by omega)

theorem seed_blank (b c : Train) (w : Nat) (i : Int) (l : 1+↑(w.log2:Nat)<i) :
    seed b c w i=false := by
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Double.Live
