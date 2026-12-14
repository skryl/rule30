import Rule30.WatchHeadBalancesEdit

/-!
Two freely chosen natural numbers. Each has a unary distance and a
separate parity bit. Both distances advance by 512 every operation.
A parity write chooses which of the two counters gets the next unit.
The address alternates, so each pair of operations adds one to each.
-/
namespace Rule30.HeadBalances
open HeadSplit (odd)

structure Counts where
  a : Nat
  b : Nat
  q : Bool
  half : Bool
  u : Bool
  w : Bool
  deriving DecidableEq

def Counts.bits (s : Counts) : Bits := ⟨s.q,odd s.a,odd s.b,s.u,s.w⟩

def Counts.next (s : Counts) : Counts :=
  ⟨s.a+(!s.q).toNat,s.b+s.q.toNat,!s.q,!s.half,s.bits.step.u,s.bits.step.w⟩

def measure (n : Nat) (chosen half : Bool) : Int :=
  1024+1024*n + if half then (if chosen then 512 else -512) else 0

def Counts.left (s : Counts) := -measure s.a (!s.q) s.half
def Counts.right (s : Counts) := measure s.b s.q s.half

def amount (d : Int) (p : Bool) :=
  let m := ((d-1024)/1024).toNat
  m + (odd m ^^ p).toNat

theorem margin (n : Nat) (chosen half : Bool) : 512≤measure n chosen half := by
  cases chosen <;> cases half <;> simp [measure] <;> omega

theorem measurement (n : Nat) (q p : Bool) :
    measure (n+q.toNat) (!q) (!p) = measure n q p + 512 := by
  cases q <;> cases p <;> simp [measure] <;> omega

theorem amount_eq (n : Nat) (q p : Bool) : amount (measure n q p) (odd n)=n := by
  by_cases a : p=true ∧ q=false
  · have u : measure n q p=512+1024*n := by simp [measure,a.1,a.2];omega
    by_cases z : n=0
    · rw [u,z]
      decide
    have w : ((measure n q p-1024)/1024).toNat=n-1 := by rw [u];omega
    have b : odd (n-1)=(!odd n) := by
      have g := HeadSplit.parity (n-1)
      rw [show n-1+1=n by omega] at g
      rw [g,Bool.not_not]
    rw [amount,w,b]
    cases odd n <;> simp <;> omega
  have w : ((measure n q p-1024)/1024).toNat=n := by
    cases p <;> cases q <;> simp [measure] at * <;> omega
  simp [amount,w]

theorem phase_eq (n : Nat) (q p : Bool) : decide (measure n q p%1024=512)=p := by
  cases p <;> cases q <;> simp [measure] <;> omega

variable (s : Counts)

theorem Counts.bounds : s.left ≤ -512 ∧ 512 ≤ s.right := by
  have h := margin s.a (!s.q) s.half
  exact ⟨by rw [Counts.left];omega,margin ..⟩

theorem Counts.edges : s.next.left=s.left-512 ∧ s.next.right=s.right+512 := by
  change -measure (s.a+(!s.q).toNat) (!(!s.q)) (!s.half) =
    -measure s.a (!s.q) s.half-512 ∧ _=_
  rw [measurement]
  exact ⟨by omega,measurement ..⟩

theorem Counts.bits_next : s.next.bits=s.bits.step := by
  have g (n : Nat) (q : Bool) : odd (n+q.toNat)=(odd n ^^ q) := by
    cases q <;> simp [HeadSplit.parity]
  simp [Counts.next,Counts.bits,Bits.step,g]

theorem Counts.grow :
    s.next.next.a=s.a+1 ∧ s.next.next.b=s.b+1 ∧
    s.next.next.q=s.q ∧ s.next.next.half=s.half := by
  cases h : s.q <;> simp [Counts.next,h]

def Counts.iterate (s : Counts) : Nat → Counts
  | 0 => s
  | n+1 => (s.iterate n).next

theorem Counts.together (r : Nat) :
    (s.iterate (2*r)).a=s.a+r ∧ (s.iterate (2*r)).b=s.b+r ∧
    (s.iterate (2*r)).q=s.q ∧ (s.iterate (2*r)).half=s.half := by
  induction r with
  | zero => simp [Counts.iterate]
  | succ r ih =>
    have u := (s.iterate (2*r)).grow
    rw [Nat.mul_succ,show 2*r+2=2*r+1+1 by omega,Counts.iterate,Counts.iterate,
      u.1,u.2.1,u.2.2.1,u.2.2.2,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    simp [Nat.add_assoc]

end Rule30.HeadBalances
