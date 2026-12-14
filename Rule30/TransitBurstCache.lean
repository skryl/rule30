import Rule30.TransitBurstFrame

/-!
The first digit of high memory is also present at every operation. Its
moving address and the possible inversion used to store it are determined
by the five literal bits at the port.
-/
namespace Rule30.Transit.Burst

structure Cache where
  p : Port
  b : Bool
deriving DecidableEq

def odd (n : Nat) := decide (n%2=1)

theorem odd_succ (n : Nat) : odd (n+1)= !odd n := by
  by_cases h : n%2=0
  · simp [odd,h,show (n+1)%2=1 by omega]
  simp [odd,show n%2=1 by omega,show (n+1)%2=0 by omega]

namespace Cache

def step (c : Cache) : Cache := ⟨c.p.step,c.b ^^ c.p.carry⟩
def after (c : Cache) : Nat → Cache
  | 0 => c
  | n+1 => (c.after n).step

variable (c : Cache)

theorem add (n m : Nat) : c.after (n+m)=(c.after n).after m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,after,ih];rfl

theorem port (n : Nat) : (c.after n).p=c.p.after n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after,step,Port.after,← ih]

theorem keep (n : Nat) : (c.after n).p.anchor=c.p.anchor := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after,step,Port.keep,ih]

theorem turn : c.after 8=⟨c.p,!c.b⟩ := by
  have h : ∀ s d e q v b : Bool,
      let u : Port := ⟨s,d,e,q,v⟩
      (Cache.mk u b).after 8=⟨u,!b⟩ := by decide +kernel
  exact h c.p.s c.p.d c.p.e c.p.q c.p.v c.b

/-- Align the row with the gate before the next rising write. -/
theorem back : (Cache.mk c.p.anchor (!c.b)).after (8-c.p.wait)=c := by
  have h : ∀ s d e q v b : Bool,
      let u : Port := ⟨s,d,e,q,v⟩
      (Cache.mk u.anchor (!b)).after (8-u.wait)=⟨u,b⟩ := by decide +kernel
  exact h c.p.s c.p.d c.p.e c.p.q c.p.v c.b

theorem turns (n : Nat) : c.after (8*n)=⟨c.p,c.b ^^ odd n⟩ := by
  induction n with
  | zero => simp [odd,after]
  | succ n ih =>
    rw [Nat.mul_succ,add,turn,ih,odd_succ]
    simp

end Cache

def State.cache (x : State) : Cache := ⟨x.p,odd x.high⟩

theorem State.next (x : State) : x.step.cache=x.cache.step := by
  simp only [cache,step,Cache.step]
  cases x.p.carry <;> simp [odd_succ]

end Rule30.Transit.Burst
