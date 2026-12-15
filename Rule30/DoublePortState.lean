import Rule30.Simulation

/-!
A cyclic four-bit register A and two signed registers B and C.
A nonzero A debits B. The current B parity, masked by a bit of
the program at A, controls the debit of C. All three values are
read before the transition. Both signed updates are reversible
once A is known.
-/
namespace Rule30.Double

structure State where
  a : Fin 16
  b : Int
  c : Int
  deriving DecidableEq, Repr

namespace State

def down (a : Fin 16) : Fin 16 := ⟨(a.val+15)%16,by omega⟩
def up (a : Fin 16) : Fin 16 := ⟨(a.val+1)%16,by omega⟩

def spend (a : Fin 16) (b : Int) : Bool :=
  decide (b%2=1) ^^ (0x64e5:Nat).testBit a.val

def next (s : State) : State :=
  ⟨down s.a, s.b-(if s.a=0 then 0 else 1), s.c-(spend s.a s.b).toNat⟩

def prev (s : State) : State :=
  let a := up s.a
  let b := s.b+(if a=0 then 0 else 1)
  ⟨a,b,s.c+(spend a b).toNat⟩

private theorem down_up (a : Fin 16) : down (up a)=a :=
  (show ∀ i : Fin 16, down (up i)=i by decide) a

private theorem up_down (a : Fin 16) : up (down a)=a :=
  (show ∀ i : Fin 16, up (down i)=i by decide) a

@[simp] theorem next_prev (s : State) : s.prev.next=s := by
  simp [prev,next,down_up]

@[simp] theorem prev_next (s : State) : s.next.prev=s := by
  simp [prev,next,up_down]

theorem step_bounds (s : State) :
    (s.next.b=s.b ∨ s.next.b=s.b-1) ∧ (s.next.c=s.c ∨ s.next.c=s.c-1) := by
  constructor
  · by_cases a : s.a=0 <;> simp [next,a]
  cases h : spend s.a s.b <;> simp [next,h]

/-- Offsets of C and even offsets of B do not change the command. -/
def shift (s : State) (i j : Int) : State := ⟨s.a,s.b+2*i,s.c+j⟩

theorem shift_next (s : State) (i j : Int) :
    (shift s i j).next=shift s.next i j := by
  have h : spend s.a (s.b+2*i)=spend s.a s.b := by
    rw [spend,spend,show (s.b+2*i)%2=s.b%2 by omega]
  simp only [shift,next,h]
  congr 1 <;> omega

theorem shift_run (s : State) (i j : Int) (n : Nat) :
    iterateSource next (shift s i j) n=shift (iterateSource next s n) i j := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateSource,iterateSource,shift_next,ih]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem small32 : ∀ (a : Fin 16) (p : Bool),
    iterateSource next ⟨a,p.toNat,0⟩ 32=⟨a,(p.toNat:Int)-30,-16⟩ := by
  decide +kernel

theorem next32 (s : State) : iterateSource next s 32=⟨s.a,s.b-30,s.c-16⟩ := by
  let p := decide (s.b%2=1)
  have e : (p.toNat:Int)+2*(s.b/2)=s.b := by
    by_cases h : s.b%2=1 <;> simp [p,h] <;> omega
  have q : shift ⟨s.a,p.toNat,0⟩ (s.b/2) s.c=s := by simp [shift,e]
  rw [← q,shift_run,small32]
  simp only [shift]
  congr 1 <;> omega

end State
end Rule30.Double
