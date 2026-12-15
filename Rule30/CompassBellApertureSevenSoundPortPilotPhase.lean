import Rule30.WatchHeadCanalOdd
import Rule30.WatchHeadCanalTrain

/-! A raw delimiter at address j, on an arbitrary header. Multiplying
the strobe by one or three aligns all three legal cases at one tap.
The choice uses one sample of a reference independent of the input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open HeadContact (Train)

theorem displacement (e : Train) (k a : Nat) :
    Rightmost (e.phase (a+2^k)) (e.phase a) (e.ray k) := by
  have f : Rightmost (e.phase (2^k)) (e.phase 0) (e.ray k) := by
    rw [e.zero,←Nat.mul_one (2^k)]
    constructor
    · rw [e.value,e.start.2 _ (by unfold Train.ray;have := (e.bounds k).1;omega)]
      decide
    intro i hi
    by_cases u : i<e.site
    · rw [e.clear k 1 i hi u,e.start.2 _ u]
    exact e.reset _ _ (by omega)
  have g := Ruler.front f (e.period*a)
  rwa [←e.phase_add,←e.phase_add,Nat.zero_add,Nat.add_comm _ a] at g

theorem cycle (e : Train) (k a m : Nat) :
    e.phase (a+2^k*(2*m)) (e.ray k)=e.phase a (e.ray k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a+2^k*(2*(m+1))=a+2^k*(2*m)+2^k+2^k by
      rw [Nat.mul_succ 2 m,Nat.mul_add];omega]
    rw [Bool.eq_not_of_ne (displacement _ _ _).1,
      Bool.eq_not_of_ne (displacement _ _ _).1,Bool.not_not]
    exact ih

variable (e : Train) (j : Nat)

def turn := e.phase (2^(j+1)) (e.ray (j+2))
def scale := 2*(turn e j).toNat+1
def offset := (if turn e j then 1 else 3)*2^j
def rank (v : Word) := scale e j*Queue.launch j v+offset e j

theorem expand (v : Word) :
    rank e j v=2^j*(scale e j*(body v+1)+(if turn e j then 1 else 3)) := by
  rw [rank,formula,offset,Nat.mul_left_comm (scale e j),
    Nat.mul_comm _ (2^j),Nat.mul_add (2^j)]

theorem vacant : rank e j []=2^(j+2) := by
  rw [rank,formula,show body []=0 from rfl,Nat.pow_add]
  unfold scale offset
  cases turn e j <;> simp <;> omega

theorem leading (v : Word) :
    e.phase (rank e j (false::v)) (e.ray (j+2))=false := by
  have r : rank e j (false::v)=2^(j+2)*(2*(scale e j*body v+(turn e j).toNat+1)) := by
    rw [expand,body,Nat.pow_add,Nat.mul_assoc (2^j)]
    apply congrArg ((2^j)*·)
    unfold scale
    cases turn e j <;> simp <;> omega
  rw [r,e.value]
  simp

theorem active (v : Word) :
    e.phase (rank e j (true::v)) (e.ray (j+2))=false := by
  cases h : turn e j
  · have r : rank e j (true::v)=2^(j+1)+2^(j+2)*(2*(body v+1)) := by
      rw [expand,scale,h,body,Nat.pow_add,Nat.pow_add,Nat.mul_assoc (2^j) (2^2),
        ←Nat.mul_add]
      apply congrArg ((2^j)*·)
      simp
      omega
    rw [r,cycle]
    exact h
  have r : rank e j (true::v)=2^(j+1)+2^(j+2)+2^(j+2)*(2*(3*body v+2)) := by
    rw [expand,scale,h,body,Nat.pow_add,Nat.pow_add,Nat.mul_assoc (2^j) (2^2),
      ←Nat.mul_add,←Nat.mul_add]
    apply congrArg ((2^j)*·)
    simp
    omega
  rw [r,cycle,Bool.eq_not_of_ne (displacement _ _ _).1]
  exact congrArg Bool.not (show e.phase (2^(j+1)) (e.ray (j+2))=true from h)

theorem delimiter (v : Word) :
    e.phase (rank e j v) (e.ray (j+2))=v.isEmpty := by
  cases v with
  | nil =>
    rw [vacant,←Nat.mul_one (2^(j+2)),e.value]
    rfl
  | cons a v =>
    cases a
    · exact leading _ _ _
    exact active _ _ _

theorem openEnd (i : Int) (l : e.ray (j+2)<i) (h : i≤e.ray (j+2)+2) :
    e.phase (rank e j []) i=false := by
  rw [vacant,←Nat.mul_one (2^(j+2))]
  apply e.clear _ _ _ l
  have := (e.bounds (j+2)).1
  unfold Train.ray at h
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
