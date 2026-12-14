import Rule30.WatchHeadScalePanel

/-!
Independent upper values U and V. After one command U has increased
and V is unchanged. The lower pair now reads 10 in parity. The
next command tests the parities of U+1 and V and increments A or B.
Both output parities are then the complement of this test.
-/
namespace Rule30.HeadScale
open HeadRates (State Bits Lane tick)
open HeadSplit (odd)
open HeadCascade (left right flight)

structure Input where
  u : Nat
  v : Nat
  a : Nat
  b : Nat
  k : Bool
  p : List Bool

namespace Input
variable (c : Input)

def numbers (i : Lane) :=
  if i=0 then 2*c.a+(!odd c.u).toNat else if i=1 then 2*c.b+(!odd c.u).toNat
  else if i=2 then c.u else c.v

def state : State := ⟨c.numbers,false⟩
def near := decide (odd (c.u+1)=odd c.v)
def equal := decide (c.u+1=c.v)

def high := (c.u+1)/2+1
def low := c.v/2+1
def source := right 0 c.high
def marker := left 0 c.low
def gate := flight true c.low
def base : Int := start c.u-26
def width := (c.source-(c.marker-17)).toNat
def floor := c.base-1-↑c.width

theorem geometry :
    2070≤c.source ∧ c.marker≤ -2070 ∧ c.base+1472=c.source ∧
    c.marker= -↑c.gate ∧ c.marker-17+↑c.width=c.source ∧
    c.floor+1473=c.marker-17 ∧ c.floor<c.base := by
  simp [source,marker,base,start,gate,floor,width,left,right,flight,low,high,HeadCascade.base]
  omega

theorem gap :
    c.equal=(if c.high=c.low then c.near else false) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : c.high=c.low
  · rw [if_pos h,equal,near,decide_eq_true_iff,decide_eq_true_iff]
    unfold high low at h
    constructor
    · intro e;rw [e]
    intro e
    have f := Bool.eq_iff_iff.mp e
    simp [odd] at f
    omega
  rw [if_neg h,equal,decide_eq_true_iff]
  unfold high low at h
  simp;omega

theorem bits :
    c.state.bits=⟨!odd c.u,!odd c.u,odd c.u,odd c.v,false⟩ := by
  have e (n : Nat) (b : Bool) : odd (2*n+b.toNat)=b := by
    cases b <;> simp [odd] <;> omega
  simp [state,State.bits,numbers,e]

theorem one :
    (c.state.visit 1).bits=⟨true,false,odd (c.u+1),odd c.v,true⟩ := by
  rw [State.visit,State.update,State.visit,c.bits,HeadSplit.parity]
  cases odd c.u <;> cases odd c.v <;> rfl

theorem upper :
    (c.state.visit 1).a 2=c.u+1 ∧ (c.state.visit 1).a 3=c.v ∧
    (c.state.visit 1).bits.pick=c.near := by
  refine ⟨rfl,rfl,?_⟩
  rw [c.one,near]
  cases odd (c.u+1) <;> cases odd c.v <;> rfl

theorem two :
    (c.state.visit 2).bits=⟨!c.near,!c.near,odd (c.u+1),!odd c.v,false⟩ := by
  rw [State.visit,State.update,Bits.next,c.upper.2.2,c.one]
  cases c.near <;> simp [Bits.next]

theorem pick :
    let a := c.state.visit 1
    let b := c.state.visit 2
    (if c.near then b.a 0=a.a 0+1 ∧ b.a 1=a.a 1
     else b.a 0=a.a 0 ∧ b.a 1=a.a 1+1) := by
  have q := (c.state.visit 1).choice.2
  rw [c.upper.2.2] at q
  exact q

theorem ports :
    (seat c.state 0:Int)=c.base+26 ∧ (seat c.state 2:Int)=c.source+26 := by
  rw [seat,seat,show c.state.a 2=c.u from rfl,tick,tick]
  have a := c.geometry.2.2.1
  unfold base at *
  omega

end Input
end Rule30.HeadScale
