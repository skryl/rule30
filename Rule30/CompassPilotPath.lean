import Rule30.CompassPilotSample

/-!
One rightward route suffices for every observation. It stays still
or moves one site right on each ordinary tick. During an epoch it
passes every sample. At the join it is already on the next ray.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Queue (Panel)

def span (q : Panel) (k : Nat) := q.P*2^k
def wait (q : Panel) (k : Nat) := (q.tap k-q.tap (k+1)).toNat
def route (q : Panel) (k i : Nat) :=
  q.tap k+↑(date q k 0)+↑i-↑(min (wait q k) (i-span q k))

theorem budget (q : Panel) (k : Nat) :
    0<wait q k ∧ wait q k<4*span q k ∧
    q.tap k-↑(wait q k)=q.tap (k+1) := by
  have h := q.decreasing (show k<k+1 by omega)
  have u := (q.e.bounds (q.i+(k+1))).2
  rw [←Nat.add_assoc,HeadContact.Train.spacing,Nat.pow_succ,Nat.pow_add,
    ←Nat.mul_assoc q.e.period,←Nat.mul_assoc q.e.period,Nat.add_assoc] at u
  unfold wait span Tally.Board.P Tally.Board.tap HeadContact.Train.ray
    HeadContact.Train.spacing at *
  omega

theorem stride (q : Panel) (k i : Nat) :
    route q k (i+1)=route q k i ∨ route q k (i+1)=route q k i+1 := by
  unfold route;omega

theorem atDate (q : Panel) (k i : Nat) (h : i≤2^k) :
    route q k (q.P*i)=place q k i := by
  have := Nat.mul_le_mul_left q.P h
  rw [route,place,date,date,Nat.add_zero,Nat.mul_add]
  unfold span
  omega

theorem begin (q : Panel) (k : Nat) :
    date q k 0=6*span q k := by
  rw [date,Nat.add_zero,span];ac_rfl

theorem spacing (q : Panel) (k : Nat) : date q (k+1) 0=date q k 0+6*span q k := by
  rw [begin,begin,span,span,Nat.pow_succ,←Nat.mul_assoc q.P];omega

theorem joins (q : Panel) (k : Nat) :
    route q k (6*span q k)=route q (k+1) 0 := by
  have p := budget q k
  rw [route,route,spacing];omega

theorem traversed (q : Panel) (k i : Nat) (h : i≤2^k) :
    date q k 0+q.P*i=date q k i ∧ date q k i<date q (k+1) 0 ∧
      route q k (q.P*i)=place q k i := by
  have p : 0<span q k := Nat.mul_pos (q.e.positive _) (Nat.two_pow_pos _)
  have v : q.P*i≤span q k := Nat.mul_le_mul_left _ h
  have r : date q k 0+q.P*i=date q k i := by rw [date,date,Nat.add_zero,Nat.mul_add]
  exact ⟨r,by rw [spacing];omega,atDate _ _ _ h⟩

end Rule30.Rotor.Front.Pair.Compass.Pilot
