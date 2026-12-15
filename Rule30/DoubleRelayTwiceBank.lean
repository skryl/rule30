import Rule30.DoubleRelayTwicePass

/-! Independent borrows for two consecutive subtractions across an
arbitrary number of binary digits. Each digit has a single opening
and two successive writes on the same moving ray. -/
namespace Rule30.Two.Feedback.Five.Twice
open Control Recurrent

def bit (a : Nat) := decide (a%2=1)

def tape (a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => codes (bit a) ++ tape (a/2) k

def sample (f : Row → Bool) (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => (f x).toNat+2*sample f (advance x) k

def visit (x : Row) (k : Nat) := frame x (12*k)
def borrow (a : Nat) (q : Bool) := q && decide (a=0)
def debit (a k : Nat) (q : Bool) := a+2^k*(borrow a q).toNat-q.toNat

def Bank (x : Row) (a k : Nat) (y : Row) (q c : Bool) :=
  Held x (Dense.load (tape a k) y) (flags q c)

theorem tapeLength (a k : Nat) : (tape a k).length=12*k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [tape,List.length_append,length,ih,Nat.mul_succ,Nat.add_comm]

theorem tapeSafe (a k : Nat) : (tape a k).all Dense.safe=true := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [tape,List.all_append,valid,ih];rfl

theorem visitStep (x : Row) (k : Nat) :
    visit x (k+1)=visit (advance x) k := by
  unfold visit advance
  rw [Nat.mul_succ,Nat.add_comm,frame_add]

theorem visitSite (x : Row) (k : Nat) (j : Int) :
    visit x k j=run x (156*k) (j-72*k) := by
  rw [visit,frame,show 13*(12*k)=156*k by omega]
  congr 1;omega

theorem amountBound (f : Row → Bool) (x : Row) (k : Nat) : sample f x k<2^k := by
  induction k generalizing x with
  | zero => rw [sample];decide
  | succ k ih =>
    rw [sample,Nat.pow_succ]
    have := ih (advance x)
    cases f x <;> simp <;> omega

private theorem unit (d q : Bool) :
    (d ^^ q).toNat+q.toNat=d.toNat+2*(q && !d).toNat := by
  decide +revert +kernel

private theorem combine (a : Nat) (b q : Bool) :
    borrow a (q && !b)=borrow (b.toNat+2*a) q := by
  cases b <;> cases q <;> simp [borrow] <;> omega

theorem split (a : Nat) : (bit a).toNat+2*(a/2)=a := by
  unfold bit
  by_cases e : a%2=1 <;> simp [e] <;> omega

variable {x y : Row} {a k : Nat} {q c : Bool}

theorem Bank.first (v : Bank x a (k+1) y q c) :
    At x (bit a) (Dense.load (tape (a/2) k) y) q c := by
  rw [Bank,tape,Device.tape_append] at v
  exact v

theorem Bank.next (v : Bank x a (k+1) y q c) :
    Bank (advance x) (a/2) k y (q && !bit a) (c && !middle x) := v.first.next

theorem Bank.run (v : Bank x a k y q c) (l : a<2^k) :
    sample read x k=a ∧
    sample middle x k+q.toNat=a+2^k*(borrow a q).toNat ∧
    sample closed x k+c.toNat=sample middle x k+2^k*(borrow (sample middle x k) c).toNat ∧
    Held (visit x k) y (flags (borrow a q) (borrow (sample middle x k) c)) := by
  induction k generalizing x a q c with
  | zero =>
    rw [Nat.pow_zero] at l
    have e : a=0 := by omega
    subst a
    simp only [sample,Nat.pow_zero,borrow,decide_true,Bool.and_true,visit,Nat.mul_zero,frame_zero,
      Nat.zero_add,Nat.one_mul]
    exact ⟨trivial,trivial,trivial,v⟩
  | succ k ih =>
    rw [Nat.pow_succ] at l
    have m := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr l
    obtain ⟨o,b,e,t⟩ := ih v.next m
    have h := v.first.two
    have r := unit (bit a) q
    rw [←h.2.1] at r
    have s := unit (middle x) c
    rw [←h.2.2.2.2] at s
    rw [combine,split] at b t
    rw [combine] at e t
    rw [sample,sample,sample,h.1,o,Nat.pow_succ,visitStep]
    have power (m : Nat) : 2^k*2*m=2*(2^k*m) := by
      rw [Nat.mul_comm (2^k),Nat.mul_assoc]
    rw [power,power]
    have f := split a
    exact ⟨f,by omega,by omega,t⟩

theorem Bank.twice (v : Bank x a k y q c) (l : a<2^k) :
    sample read x k=a ∧
    sample middle x k=debit a k q ∧
    sample closed x k=debit (debit a k q) k c ∧
    Held (visit x k) y (flags (borrow a q) (borrow (debit a k q) c)) := by
  obtain ⟨o,b,e,t⟩ := v.run l
  have f : sample middle x k=debit a k q := by unfold debit;omega
  rw [f] at e t
  exact ⟨o,f,by rw [debit];omega,t⟩

end Rule30.Two.Feedback.Five.Twice
