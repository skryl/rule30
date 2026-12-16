import Rule30.ForwardLoomBraidRelayLoop

/-! Parallel finite cone checks. Lane j takes the j-th possible eastern
continuation. Every lane evolves by exactly the same scalar Rule 30. -/
namespace Rule30.ForwardLoom.Braid.Trio
open Packet (evolve agree)
open Plan.Packed (ones ones_bit join bit update update_bit join_left join_right pack pack_bit)

def Match (L r j a n : Nat) := ∀ i<n, bit L r i j=a.testBit i

def flat (L x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join L n (flat L x n) (if x.testBit n then ones L else 0)

def free (L : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join L n (free L n) (pack (fun j => j.testBit n) L)

variable {L r s j x y n k : Nat}

theorem broadcast (l : j<L) : Match L (flat L x n) j x n := by
  induction n with
  | zero => intro i h;omega
  | succ n ih =>
    intro i h
    rw [flat]
    by_cases a : i<n
    · rw [join_left l a,ih _ a]
    rw [show i=n by omega,join_right (by omega)]
    cases z : x.testBit n <;> simp [bit,l]

theorem choices (l : j<L) : Match L (free L k) j j k := by
  induction k with
  | zero => intro i h;omega
  | succ k ih =>
    intro i h
    rw [free]
    by_cases a : i<k
    · rw [join_left l a,ih _ a]
    rw [show i=k by omega,join_right (by omega)]
    simp [bit,pack_bit,l]

theorem append (l : j<L) (h : Match L r j x n) (g : Match L s j y k) :
    Match L (join L n r s) j (join 1 n x y) (n+k) := by
  intro i u
  by_cases a : i<n
  · rw [join_left l a,h _ a]
    simpa only [bit,Nat.one_mul,Nat.add_zero] using
      (join_left (L:=1) (x:=x) (y:=y) (j:=0) (by decide) a).symm
  rw [join_right (by omega),g _ (by omega)]
  simpa only [bit,Nat.one_mul,Nat.add_zero] using
    (join_right (L:=1) (x:=x) (y:=y) (j:=0) (i:=i) (n:=n) (by omega)).symm

def laneRun (L r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => laneRun L (update L r) t

theorem step (h : Match L r j x n) : Match L (update L r) j (update 1 x) (n-2) := by
  intro i l
  rw [update_bit,h _ (by omega),h _ (by omega),h _ (by omega)]
  simpa only [bit,Nat.one_mul,Nat.add_zero] using (update_bit (L:=1) (i:=i) (j:=0) x).symm

theorem after (h : Match L r j x n) (t : Nat) :
    Match L (laneRun L r t) j (evolve x t) (n-2*t) := by
  induction t generalizing r x n with
  | zero => exact h
  | succ t ih =>
    rw [show n-2*(t+1)=n-2-2*t by omega]
    exact ih (step h)

theorem reflect (l : j<L) (h : Match L r j x n)
    (e : agree (L*n) r (flat L y n)=true) : agree n x y=true := by
  rw [agree,beq_iff_eq] at e ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<n
  · have u := congrArg (fun z => z.testBit (L*i+j)) e
    have g : L*i+j<L*n := by
      have t := Nat.mul_le_mul_left L a
      rw [Nat.mul_succ] at t
      omega
    simp only [Nat.testBit_and,ones_bit,decide_eq_true g,Bool.and_true] at u
    simp only [Nat.testBit_and,ones_bit,decide_eq_true a,Bool.and_true]
    exact ((h i a).symm.trans u).trans (broadcast l i a)
  simp [Nat.testBit_and,a]

end Rule30.ForwardLoom.Braid.Trio
