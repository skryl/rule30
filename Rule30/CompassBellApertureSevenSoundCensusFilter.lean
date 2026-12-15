import Rule30.CompassBellApertureSevenSoundCensusTime

/-! The control program is compiled from the length alone. It
can ask for ordinary data literals, never for the selector. The
leaf tests only the constant accumulated by that branch of the
formula generator. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)
open Transfer (ones)
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington renaming rank → height

def rounded (k : Nat) := k+2+k%2
def check (k : Nat) := decide (rounded k=2^(rounded k).log2)

theorem checked (k : Nat) : check k=true ↔ Power (rounded k) := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro h;exact ⟨_,h⟩
  rintro ⟨d,g⟩
  rw [g,Nat.log2_two_pow]

abbrev Test := Formula Nat

def choose (i : Nat) (x y : Test) : Test :=
  .neg (.both (.neg (.both (.atom i) x)) (.neg (.both (.neg (.atom i)) y)))

def query : Nat → Nat → Nat → Test
  | 0,_,k => if check k then .neg .zero else .zero
  | n+1,i,k => choose i (query n (i+1) (k+1)) (query n (i+1) k)

def filter (n : Nat) := query n 0 0
def input (v : Bits) (i : Nat) := v[i]?.getD false
def switches (v : Bits) := RelayGate.program (filter v.length) (input v)
def sizeAt (n : Nat) := RelayGate.count (filter n)

theorem selects (v : Nat → Bool) (i : Nat) (x y : Test) :
    (choose i x y).eval v=if v i then x.eval v else y.eval v := by
  simp only [choose,Formula.eval]
  cases v i <;> simp

theorem evaluate (v : Bits) (x : Nat → Bool) (i k : Nat)
    (h : ∀j<v.length,x (i+j)=input v j) :
    (query v.length i k).eval x=check (k+ones v) := by
  induction v generalizing i k with
  | nil =>
    rw [List.length_nil,query,ones,Nat.add_zero]
    cases check k <;> rfl
  | cons b v ih =>
    have e : x i=b := h 0 (by simp)
    have g (j : Nat) (l : j<v.length) : x (i+1+j)=input v j := by
      rw [show i+1+j=i+(j+1) by omega]
      exact h (j+1) (by simpa)
    rw [List.length_cons,query,selects,e,ih _ _ g,ih _ _ g,ones]
    cases b <;> simp [Nat.add_assoc]

theorem predicate (v : Bits) :
    (filter v.length).eval (input v)=true ↔ Power (number v (parity v)) := by
  rw [filter,evaluate v (input v) 0 0 (by simp),Nat.zero_add,checked,number,data,ones,parityBit]
  rw [show rounded (ones v)=ones v%2+ones v+2 by unfold rounded;omega]

theorem heightBound (n i k : Nat) : height (query n i k)≤2*n := by
  induction n generalizing i k with
  | zero => rw [query];split <;> exact Nat.le_refl _
  | succ n ih =>
    have g := ih (i+1) (k+1)
    have h := ih (i+1) k
    simp only [query,choose,height]
    omega

theorem cost (n : Nat) : sizeAt n+3≤13*4^(2*n) :=
  Nat.le_trans (Rule30.Two.Barrington.cost (filter n) .a false)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (heightBound n 0 0)))

theorem switchLength (v : Bits) : (switches v).length=sizeAt v.length :=
  RelayGate.length _ _

end Rule30.Watched.Control.Seven.Edge.Sound.Census
