import Rule30.CompassGrowthCounterGuardCheck

/-!
A stationary decision, with polarity equal to the actual register
test. The launch correction uses the initial PC and total, and is
constant under redistribution between the two registers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Guard (slot stamp address)
open Fast.Delay (power)
open Scale.Fresh (single Ready)

def period (j : Nat) := 2^(j+1)
def scale (j : Nat) := 2^(4*(j+1))
def endPhase (j : Nat) := (Guard.depth j+1)/2
def index (k m i : Nat) := level (limit k) m+2*i

theorem scales (j : Nat) :
    Guard.depth j<period j ∧ period j≤scale j ∧ endPhase j<scale j := by
  have d := (Guard.bounds j).2
  have e : period j=2^j*2 := Nat.pow_succ _ _
  have g : period j≤scale j :=
    Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤4*(j+1) by omega)
  unfold endPhase
  omega

variable {k : Nat} (p : Program k)

def anchor (q : Label k) (m : Nat) :=
  let b := radix (limit k) 0 m
  let d := distance Rule30.Counter.one 0 (limit k) m
  b*pack b (tag p q).val m d+finish d

variable (c : State k) (i : Nat)

def current := source p c i
def active := amount p (current p c i)
def absolute := Guard.start p c+stamp p c i

theorem selected : amount (program p) (save p c)=amount p c := by
  unfold amount
  rw [fetched]
  cases p c.pc <;> rfl

theorem measure : (initial p c).width=(initial p c).bound :=
  measured (Guard.support p c) (Nat.le_refl _)

theorem anchored : Guard.start p c+amount p c=anchor p c.pc (total c) := by
  let b := radix (limit k) 0 (total c)
  let d := distance Rule30.Counter.one 0 (limit k) (total c)
  let z := b*pack b (tag p c.pc).val (total c) d
  have f : 2*total c+4<d := (enough (w:=0) single (limit k) (total c)).1
  have y := bounds p c
  rw [Guard.start,measure]
  change (0+2*(z+(finish d-amount (program p) (save p c))))/2+amount p c=z+finish d
  rw [selected]
  unfold finish
  omega

theorem indexed : slot p c i=index k (total c) i := by
  have e := Fast.digits (program p) (save p c) (w:=0) single
  rw [Guard.slot,Guard.origin,power,measure]
  change (initial p c).bound.log2/4=0+level (limit k) (total c)+1 at e
  rw [e,Nat.add_sub_cancel,Nat.zero_add]
  rfl

theorem length :
    (state (initial p c) i).width+2=2*absolute p c i := by
  have e := (Guard.regular p c).synced.1
  rw [Guard.width]
  unfold absolute Guard.start stamp
  omega

theorem range :
    let j := address p c i
    scale j<absolute p c i ∧ absolute p c i≤2*scale j ∧ active p c i<scale j := by
  let j := address p c i
  let u := state (initial p c) i
  obtain ⟨_,r,f,h⟩ := (Guard.stage p c i).result
  have e : power u=j+1 := by unfold u j address;omega
  have l : 2*total (current p c i)+4<power u := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) r
  have y : active p c i≤total (current p c i) := bounds p _
  have q : j+1<2^(j+1) := Nat.lt_two_pow_self
  have b : j+1<scale j := Nat.lt_of_lt_of_le q (scales j).2.1
  have z : u.width+2=2*absolute p c i := length p c i
  change 2^(4*power u+1)≤u.width at f
  change u.width<2^(4*power u+2) at h
  rw [e,Nat.pow_succ] at f
  rw [e,Nat.pow_succ _ (4*(j+1)+1),Nat.pow_succ] at h
  change scale j<_ ∧ _≤2*scale j ∧ _<scale j
  unfold scale at *
  omega

theorem separated :
    let j := address p c i
    16*scale j<absolute p c (i+1) := by
  let j := address p c i
  have b := (Guard.growth p c i).1
  have e : 16*scale j=2^(4+4*(j+1)) := by rw [Nat.pow_add];rfl
  have f : 4+4*(j+1)≤4*(address p c (i+1)+1) := by unfold j;omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq e) (Nat.pow_le_pow_right (by decide) f)) (range p c _).1

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
