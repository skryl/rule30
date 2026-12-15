import Rule30.TwoFiveVelocityAdaptive

/-! The guarded timing branch is closed under finite composition.
Each branch includes a physical growth interval, a sequence of
signed openings and a fresh guard for the next operation. -/
namespace Rule30.Two.Feedback.Five.Adaptive
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Arrival (size choose latency receiver resume scale inlet Trial)
open Routing.Op (Pins LeftEq)
open Ruler (frame)

def limit (k w : Nat) := scale (w+2)*(k+1)
def rays (n : Nat) := 143+940*size n+7569
def duration (n : Nat) (q : Bool) := 78+820*size n+latency (choose q n)

def prepare (n : Nat) (inv : Bool) (y : Row) := Velocity.feed (size n) (receiver inv y)
def station (x : Row) (n : Nat) := checkpoint (Velocity.head x) (size n)

def Timed (x : Row) (n : Nat) :=
  Velocity.observe x (size n) ∧
    ∀ i, i≤choose (x 0) n →
      Trial (frame (inlet (station x n)) (129280*i))
        false true true (decide (i=choose (x 0) n))

variable {x y : Row} {inv : Bool} {k n w : Nat}

theorem limit.pos (k w : Nat) : 0<limit k w :=
  Nat.mul_pos (Arrival.scale.pos _) (Nat.succ_pos _)

theorem duration.eq (pos : 0<n) (q : Bool) :
    duration n q=122+472320*n+129280*choose q n := by
  have := Arrival.size.eq pos
  unfold duration latency
  omega

theorem atStation (x : Row) (i : Nat) :
    checkpoint (Velocity.head x) i=Guarded.after x (78+820*i) (143+940*i) := by
  rw [←Guarded.after_after]
  unfold checkpoint Velocity.head Guarded.after
  simp [Int.neg_mul]

theorem launch (h : Pins x (rays n+w) (prepare n inv y)) (g : x 1=true) (pos : 0<n) :
    Velocity.observe x (size n) ∧ Pins (station x n) (7569+w) (receiver inv y) := by
  let z : Row := fun j => if j<0 then prepare n inv y j else x j
  have same (j : Int) (lo : -(↑(rays n+w:Nat):Int)≤j) : x j=z j := by
    unfold z
    split
    · exact h _ lo (by assumption)
    rfl
  have eq (i : Nat) (hi : i≤size n) (j : Int) (lo : -(↑(7569+w:Nat):Int)≤j) :
      checkpoint (Velocity.head x) i j=checkpoint (Velocity.head z) i j := by
    rw [atStation,atStation]
    exact Ruler.same same _ _ (by unfold rays;omega)
  have ready : LeftEq z (Velocity.feed (size n) (receiver inv y)) := fun _ hi => if_pos hi
  have guard : z 1=true := (same _ (by omega)).symm.trans g
  have len : 0<size n := by have := Arrival.size.eq pos;omega
  constructor
  · intro i gt le
    have a := Velocity.all ready guard _ gt le
    rw [←same 0 (by omega)] at a
    exact a.copy (fun _ hi => eq _ le _ (by omega))
  have b := (Velocity.route len ready guard).2
  exact fun j lo hi => (eq _ (Nat.le_refl _) _ lo).trans (b _ hi)

theorem pass (h : Pins x (rays n+w) (prepare n inv y)) (g : x 1=true)
    (pos : 0<n) (d : scale (w+2) ∣ n) :
    let z := Guarded.after x (duration n (x 0)) (rays n)
    Timed x n ∧ Pins z w y ∧ z 0=(inv ^^ x 0) ∧ z 1=true := by
  obtain ⟨v,l⟩ := launch h g pos
  have len : 0<size n := by have := Arrival.size.eq pos;omega
  have r : Record (size (choose (x 0) n)) (station x n) := by
    rw [show size (choose (x 0) n)=Velocity.magnitude (x 0) (size n) by cases x 0 <;> rfl]
    exact v _ len (Nat.le_refl _)
  have ok : scale (w+2) ∣ choose (x 0) n := by unfold choose;split <;> first | assumption | exact ⟨0,(Nat.mul_zero _).symm⟩
  obtain ⟨a,b⟩ := Arrival.handoff l r ok
  rw [Arrival.resume.actual,station,atStation,Guarded.after_after,
    show decide (0<choose (x 0) n)=x 0 by cases x 0 <;> simp [choose,pos]] at b
  exact ⟨⟨v,fun _ hi => a.command r hi⟩,b⟩

/-- The unrestricted parameter k increases the nonzero branch length
in multiples of the recurrence bound for the remaining instructions. -/
def branch (inv : Bool) (k : Nat) : Card where
  cells w := rays (limit k w)
  ticks w := duration (limit k w)
  act q := inv ^^ q
  make w := prepare (limit k w) inv
  observed w x := Timed x (limit k w)
  send := by
    intro w x y h g
    exact pass h g (limit.pos k w) ⟨k+1,rfl⟩

theorem branch.delta (inv : Bool) (k w : Nat) :
    (branch inv k).ticks w true=(branch inv k).ticks w false+129280*limit k w := by
  change duration (limit k w) true=duration (limit k w) false+129280*limit k w
  simp [duration.eq (limit.pos k w),choose]

end Rule30.Two.Feedback.Five.Adaptive
