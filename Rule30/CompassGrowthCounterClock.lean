import Rule30.CompassGrowthCounter

/-!
Launch the X tests at 31P and Y tests at 32P. At 32P the
same marker reaches the receiver four taps lower, whose
period is 16P. That last observation executes the extra INC.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter
open Ruler (frame add)

def Slot.out : Slot → Bool
  | .move _ o _ => o
  | .grow _ | .boot _ => false

def Slot.phase : Slot → Nat
  | .move _ o _ => if o then 31 else 32
  | .grow _ | .boot _ => 2

def Slot.extra : Slot → Bool
  | .move .. => false
  | .grow _ | .boot _ => true

namespace Track
variable (q : Track)

def base (p : Slot) := p.phase*q.period p.index
def time (p : Slot) := q.base p+q.age p
def row (p : Slot) := frame q.d.tape.e.seed (q.time p)
def cost (p : Slot) := q.time (q.next p)-q.time p

theorem limits {p : Slot} (h : q.Valid p) :
    q.start p.index≤q.age p ∧ q.age p≤q.finish p.index := by
  cases p with
  | move j o s => exact h
  | grow j => exact ⟨(q.bounds _).2.1,Nat.le_refl _⟩
  | boot s => exact ⟨h.1,Nat.le_of_lt h.2.1⟩

theorem interval {p : Slot} (h : q.Valid p) :
    (p.j=0 ∨ 31*q.period p.j<q.time p) ∧ 2*q.period p.j<q.time p ∧
      q.time p<48*q.period p.j := by
  have a := q.limits h
  have b := q.bounds p.index
  cases p with
  | boot s =>
    simp [time,base,Slot.phase,Slot.index,Slot.j,age] at a b ⊢
    omega
  | move j o s =>
    cases o <;> simp [time,base,Slot.phase,Slot.index,Slot.j,age] at a b ⊢ <;> omega
  | grow j =>
    simp [time,base,Slot.phase,Slot.index,Slot.j,age,q.stride] at a b ⊢
    omega

def delay (j : Nat) (out extra done : Bool) :=
  if done then
    if out then q.period j+q.start j-q.finish j
    else if extra then 29*q.period j+q.start j-q.finish j
    else q.finish (j+1)-q.finish j
  else if extra then 29*q.period j else 1

theorem duration {p : Slot} (h : q.Valid p) :
    0<q.cost p ∧
      q.cost p=q.delay p.index p.out p.extra (decide (q.age p=q.finish p.index)) := by
  cases p with
  | boot s =>
    have b := q.bounds 0
    simp only [Valid] at h
    have e : s≠q.finish 0 := by omega
    simp [cost,next,time,base,Slot.phase,Slot.index,Slot.out,Slot.extra,age,delay,e]
    omega
  | grow j =>
    have b := q.bounds (j+1)
    simp [cost,next,time,base,Slot.phase,entry,Slot.index,Slot.out,Slot.extra,age,delay]
    omega
  | move j o s =>
    have a := q.slack j
    have b := q.bounds j
    simp only [Valid] at h
    by_cases e : s=q.finish j
    · cases o <;> simp [cost,next,e,time,base,Slot.phase,entry,Slot.index,Slot.out,
        Slot.extra,age,delay,q.stride] <;> omega
    cases o <;> simp [cost,next,e,time,base,Slot.phase,entry,Slot.index,Slot.out,
      Slot.extra,age,delay] <;> omega

theorem step {p : Slot} (h : q.Valid p) :
    q.time p+q.cost p=q.time (q.next p) ∧ frame (q.row p) (q.cost p)=q.row (q.next p) := by
  have u : q.time p<q.time (q.next p) := Nat.lt_of_sub_pos (q.duration h).1
  have a : q.time p+q.cost p=q.time (q.next p) := Nat.add_sub_of_le (Nat.le_of_lt u)
  exact ⟨a,by rw [row,←add,a,row]⟩

def elapsed (p : Slot) : Nat → Nat
  | 0 => 0
  | k+1 => q.cost p+elapsed (q.next p) k

theorem trajectory {p : Slot} (h : q.Valid p) (k : Nat) :
    let v := iterateSource q.next p k
    k≤q.elapsed p k ∧ q.Valid v ∧ q.time p+q.elapsed p k=q.time v ∧
      frame (q.row p) (q.elapsed p k)=q.row v ∧
      q.report v=iterateSource (Two.step program) (q.report p) k := by
  induction k generalizing p with
  | zero => exact ⟨Nat.zero_le _,h,rfl,Ruler.origin _,rfl⟩
  | succ k ih =>
    have a := (q.duration h).1
    have b := q.step h
    simp only [iterateSource,elapsed,add,b.2,←q.instruction h]
    obtain ⟨e,f,g,u⟩ := ih (q.fresh h)
    exact ⟨by omega,f,by rw [←Nat.add_assoc,b.1,g],u⟩

end Track
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter
