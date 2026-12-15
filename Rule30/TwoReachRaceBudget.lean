import Rule30.TwoReachRaceClock

/-!
Linear physical time through the first h+1 source steps. Only five
low slots per step recur in the tail. All remaining slots are
bounded in total by a constant for each pair of shapes.
-/
namespace Rule30.Two.Reach.Race
open First
open Feedback.Five (State)
variable (d e : Shape) (p : Plan)

def extra (d : Shape) (h : Nat) := (d.candidates h).length*First.unit d.m
def amount (d : Shape) (h : Nat) := d.seen h*First.unit d.m
def capacity (d : Shape) := d.cap*First.unit d.m

theorem accumulated (h : Nat) :
    amount d (h+1)=amount d h+extra d (h+1) := by
  unfold amount extra
  rw [Shape.step_seen,Nat.add_mul]

theorem one_bound (g : Op) (h : Nat) :
    (wires d e h g).length≤extra d h+extra e h := by
  cases g with
  | left rot =>
    rw [wires,List.length_map]
    exact Nat.le_trans (d.size h rot) (Nat.le_add_right _ _)
  | right rot =>
    rw [wires,List.length_map]
    exact Nat.le_trans (e.size h rot) (Nat.le_add_left _ _)

theorem stage_bound (h : Nat) :
    (p.flatMap (wires d e h)).length≤p.length*(extra d h+extra e h) := by
  induction p with
  | nil => simp
  | cons g p ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := one_bound d e g h
    omega

theorem first_count :
    count d e p 0=(p.flatMap (wires d e 0)).length+5 := by
  simp [count,Flow.count,Flow.series,Flow.mark,stages]

theorem next_count (h : Nat) :
    count d e p (h+1)=count d e p h+(p.flatMap (wires d e (h+1))).length+5 := by
  simp [count,Flow.count,Flow.series,Flow.mark,stages]
  omega

theorem total (h : Nat) :
    5*(h+1)≤count d e p h ∧
    count d e p h≤5*(h+1)+p.length*(amount d h+amount e h) := by
  induction h with
  | zero =>
    have l := stage_bound d e p 0
    rw [show amount d 0=extra d 0 by rfl,show amount e 0=extra e 0 by rfl,first_count]
    omega
  | succ h ih =>
    rw [next_count,accumulated,accumulated,show
      amount d h+extra d (h+1)+(amount e h+extra e (h+1))=
      (amount d h+amount e h)+(extra d (h+1)+extra e (h+1)) by omega,Nat.mul_add p.length]
    have := stage_bound d e p (h+1)
    omega

def budget := p.length*(capacity d+capacity e)

theorem bounds (h : Nat) :
    195*(h+1)≤tick d e p h ∧ tick d e p h≤195*(h+1)+39*budget d e p := by
  have f (a : Shape) : amount a h≤capacity a := Nat.mul_le_mul_right _ (a.bounded h)
  have g := Nat.mul_le_mul_left p.length (Nat.add_le_add (f d) (f e))
  have := total d e p h
  unfold tick budget
  omega

theorem idle {k : Nat} (a : d.Total k) (b : e.Total k) {h : Nat} (l : k≤h) :
    p.flatMap (wires d e h)=[] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro g _
  cases g <;> simp [wires,Shape.script,Shape.empty a l,Shape.empty b l,First.script,Unique.choose]

theorem steady {k : Nat} (a : d.Total k) (b : e.Total k) (n : Nat) :
    count d e p (k+n)=count d e p k+5*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,next_count,idle d e p a b (by omega),List.length_nil,ih]
    omega

end Rule30.Two.Reach.Race
