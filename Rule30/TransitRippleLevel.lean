import Rule30.TransitRippleMemory

/-!
A conditional write between consecutive addresses of a nearest-one
scanner. Arbitrary gaps are allowed. The source bit is a literal
crossing output. The target bit is a literal cell with a fixed
address-dependent delay of zero or one local period. The delay is
computed from the reference word and is the same on every visit.
-/
namespace Rule30.Transit.Ripple.Level
open Ruler (frame)
open HeadContact (Train probe write Reaches Stops)

def launch (e : Train) (i k : Nat) := e.phase (2^i*k)
def source (e : Train) (i k : Nat) := launch e i k (e.ray i)
def command (e : Train) (i k : Nat) := write (launch e i k) e.site (e.distance i)
def neighbor (e : Train) (i k : Nat) := launch e i k (e.ray (i+1))
def lag (e : Train) (i : Nat) := (!neighbor e i 1).toNat
def target (e : Train) (i k : Nat) := neighbor e i (k+lag e i)
def odd (k : Nat) := decide (k%2=1)

variable (e : Train) (i k : Nat)

theorem odd.next (m : Nat) : odd (m+1)= !odd m := by
  by_cases h : m%2=1
  · simp [odd,h,show (m+1)%2=0 by omega]
  simp [odd,show m%2=0 by omega,show (m+1)%2=1 by omega]

theorem advance (m : Nat) :
    launch e i (k+m)=frame (launch e i k) (e.spacing i*m) := by
  rw [launch,launch,Nat.mul_add,e.phase_add,Train.spacing,Nat.mul_assoc]

theorem even (m : Nat) : launch e i (2*m)=launch e (i+1) m := by
  rw [launch,launch,Nat.pow_succ,Nat.mul_assoc]

theorem source.bit : source e i k=odd k := e.value _ _

theorem written :
    command e i k= !source e i k ∧
    source e i (k+1)=command e i k ∧
    probe (launch e i (k+1)) e.site (e.distance i)=command e i k := by
  have w : command e i k= !source e i k := (e.armed i k).cross
  rw [w,source.bit,source.bit,odd.next,launch,e.read]
  exact ⟨rfl,rfl,odd.next k⟩

theorem neighbor.even (m : Nat) : neighbor e i (2*m)=odd m := by
  rw [neighbor,Level.even]
  exact source.bit _ _ _

theorem neighbor.odd (m : Nat) :
    neighbor e i (2*m+1)=(neighbor e i 1 ^^ Level.odd m) := by
  induction m with
  | zero => simp [Level.odd]
  | succ m ih =>
    have eq : 2^i*(2*(m+1)+1)=2^i*(2*m+1)+2^(i+1) := by
      rw [show 2*(m+1)+1=2*m+1+2 by omega,Nat.mul_add,Nat.pow_succ]
    have a : neighbor e i (2*(m+1)+1)= !neighbor e i (2*m+1) := by
      rw [neighbor,neighbor,launch,launch,eq,e.carry]
    rw [a,ih,Level.odd.next]
    exact (show ∀ b c : Bool, (!(b ^^ c))=(b ^^ !c) by decide) _ _

theorem target.even (m : Nat) : target e i (2*m)=odd m := by
  rw [target,lag]
  cases a : neighbor e i 1 with
  | true => exact neighbor.even e i m
  | false =>
    change neighbor e i (2*m+1)=_
    rw [neighbor.odd,a,Bool.false_xor]

theorem target.odd (m : Nat) : target e i (2*m+1)= !Level.odd m := by
  rw [target,lag]
  cases a : neighbor e i 1 with
  | false =>
    change neighbor e i (2*m+1+1)=_
    rw [show 2*m+1+1=2*(m+1) by omega,neighbor.even,Level.odd.next]
  | true =>
    change neighbor e i (2*m+1)=_
    rw [neighbor.odd,a]
    simp

theorem target.cell :
    target e i k=frame (launch e i k) (e.spacing i*lag e i) (e.ray (i+1)) := by
  rw [target,neighbor,advance]

theorem lag.bound : lag e i≤1 := by
  rw [lag];cases neighbor e i 1 <;> decide

/-- A literal controlled NOT between every pair of consecutive
addresses. The control is the freshly written source bit. -/
theorem update : target e i (k+1)=(target e i k ^^ command e i k) := by
  rw [(written e i k).1,source.bit]
  rcases show k=2*(k/2) ∨ k=2*(k/2)+1 by omega with b|b
  · generalize k/2=m at b
    rw [b,target.even,target.odd,show odd (2*m)=false by simp [odd]]
    simp
  generalize k/2=m at b
  rw [b,show 2*m+1+1=2*(m+1) by omega,target.even,target.odd,odd.next,
    show odd (2*m+1)=true by simp [odd,show (2*m+1)%2=1 by omega]]
  simp

end Rule30.Transit.Ripple.Level
