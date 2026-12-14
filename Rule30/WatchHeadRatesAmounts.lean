import Rule30.WatchHeadRatesRail

/-!
There are four independently initialized numbers. The order is
A, B, U, V. A command increments exactly one of A and B and one
of U and V. The parity bits occupy the same four rays each time.
-/
namespace Rule30.HeadRates
open HeadSplit (odd)

abbrev Lane := Fin 4
abbrev Amounts := Lane → Nat

structure State where
  a : Amounts
  hand : Bool

namespace Bits

def atLane (b : Bits) (i : Lane) :=
  if i=0 then b.x else if i=1 then b.y else if i=2 then b.q else b.r

def chosen (b : Bits) (i : Lane) :=
  if i=0 then b.pick else if i=1 then !b.pick else if i=2 then !b.s else b.s

def rate (b : Bits) (i : Lane) : Nat :=
  if i=0 then 1+2*b.mode.toNat else if i=1 then 1+2*(!b.mode).toNat else 2

def travel (b : Bits) : Nat → Bits
  | 0 => b
  | n+1 => (travel b n).next

def spent (b : Bits) (i : Lane) : Nat → Nat
  | 0 => 0
  | n+1 => spent b i n + ((b.travel n).chosen i).toNat

theorem stable (b : Bits) (n : Nat) :
    (b.travel n).mode=b.mode ∧ ∀ i, (b.travel n).rate i=b.rate i := by
  have h : (b.travel n).mode=b.mode := by
    induction n with
    | zero => rfl
    | succ n ih => rw [travel,retained,ih]
  exact ⟨h,by simp [rate,h]⟩

theorem bounds (b : Bits) (i : Lane) : 1≤b.rate i ∧ b.rate i≤3 := by
  unfold rate
  split
  · cases b.mode <;> decide
  split <;> cases b.mode <;> decide

end Bits

namespace State
variable (s : State)

def bits : Bits := ⟨odd (s.a 0),odd (s.a 1),odd (s.a 2),odd (s.a 3),s.hand⟩

def next : State := ⟨fun i => s.a i + (s.bits.chosen i).toNat,!s.hand⟩

def visit : Nat → State
  | 0 => s
  | n+1 => (visit n).next

theorem parity (i : Lane) : s.bits.atLane i=odd (s.a i) := by
  have a : ∀ i : Lane, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases a i with e|e|e|e <;> rw [e] <;> rfl

theorem update : s.next.bits=s.bits.next := by
  have add (n : Nat) (q : Bool) : odd (n+q.toNat)=(odd n ^^ q) := by
    cases q <;> simp [HeadSplit.parity]
  change Bits.mk _ _ _ _ _=Bits.mk _ _ _ _ _
  simp only [next,add]
  rfl

theorem trajectory (n : Nat) :
    (s.visit n).bits=s.bits.travel n ∧
    ∀ i, (s.visit n).a i=s.a i+s.bits.spent i n := by
  induction n with
  | zero => simp [visit,Bits.travel,Bits.spent]
  | succ n ih =>
    rw [visit,update,ih.1,Bits.travel]
    exact ⟨rfl,by simp only [next,ih.1,ih.2,Bits.spent,Nat.add_assoc];trivial⟩

theorem choice :
    (if s.hand then s.next.a 2=s.a 2 ∧ s.next.a 3=s.a 3+1
     else s.next.a 2=s.a 2+1 ∧ s.next.a 3=s.a 3) ∧
    (if s.bits.pick then s.next.a 0=s.a 0+1 ∧ s.next.a 1=s.a 1
     else s.next.a 0=s.a 0 ∧ s.next.a 1=s.a 1+1) := by
  constructor
  · cases h : s.hand <;> simp [next,Bits.chosen,bits,h]
  cases h : s.bits.pick <;> simp [next,Bits.chosen,h]

end State
end Rule30.HeadRates
