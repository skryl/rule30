import Rule30.QueueDialMarksPulse

/-! To increment, consider the first two gaps strictly greater
than the stored gap. Copy the smaller one. One temporary register
is used while waiting for the second. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def rise (x : Row) (q s t r : Nat) :=
  ∃u a b,next x true q s u ∧ signal x u a ∧
    next x true q u t ∧ signal x t b ∧ r=min a b

def second (n s i : Nat) := after n s i + 2^i

theorem cost (n s i : Nat) : s+2^i<second n s i ∧ second n s i≤s+2*2^i := by
  have := bounds n s i
  unfold second;omega

variable (n : Nat) (j : Int)

theorem two (strict : Bool) (i s t : Nat) :
    (∃u,next (field n j) strict (ray i) s u ∧ next (field n j) strict (ray i) u t) ↔
      t=second n s (i+strict.toNat) := by
  constructor
  · rintro ⟨u,a,b⟩
    rw [again _ _ _ _ _ _ a.2.1] at b
    rw [(first ..).mp a] at b;exact b
  intro g
  have a := (first n j strict i s _).mpr rfl
  exact ⟨_,a,(again _ _ _ _ _ _ a.2.1).mpr g⟩

theorem atLeast (i t z : Nat) (a : signal (field n j) t z) (h : 2^i∣2^n+t) :
    ray i≤z := by
  have y := (pulse n j false i t).mpr h
  obtain ⟨w,g,l⟩ := y
  rw [singleton a g]
  exact l

theorem smaller (i u t a b : Nat) (f : threshold (field n j) true (ray i) u)
    (h : next (field n j) true (ray i) u t)
    (p : signal (field n j) u a) (q : signal (field n j) t b) : min a b=ray (i+1) := by
  have d : 2^(i+1)∣2^n+u := (pulse ..).mp f
  have e : 2^(i+1)∣2^n+t := (pulse ..).mp h.2.1
  have l := atLeast _ _ _ _ _ p d
  have r := atLeast _ _ _ _ _ q e
  obtain ⟨k,g⟩ := d
  have m : t=u+2^(i+1) := (again _ _ _ _ _ _ f).mp h
  by_cases y : k%2=1
  · have z : 2^n+u=2^(i+1)*(2*(k/2)+1) := by rw [g,show 2*(k/2)+1=k by omega]
    have := (raw _ _ _ _ _ z _).mp p;omega
  have z : 2^n+t=2^(i+1)*(2*(k/2)+1) := by
    rw [show 2*(k/2)=k by omega,Nat.mul_succ,m,←Nat.add_assoc,g]
  have := (raw _ _ _ _ _ z _).mp q;omega

theorem raised (i s t r : Nat) :
    rise (field n j) (ray i) s t r ↔ t=second n s (i+1) ∧ r=ray (i+1) := by
  constructor
  · rintro ⟨u,a,b,g,h,f,p,rfl⟩
    exact ⟨(two n j true i s t).mp ⟨_,g,f⟩,smaller _ _ _ _ _ _ _ g.2.1 f h p⟩
  rintro ⟨y,rfl⟩
  obtain ⟨u,g,f⟩ := (two n j true i s t).mpr y
  obtain ⟨a,h⟩ := existsAt n j u
  obtain ⟨b,p⟩ := existsAt n j t
  exact ⟨u,a,b,g,h,f,p,(smaller _ _ _ _ _ _ _ g.2.1 f h p).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
