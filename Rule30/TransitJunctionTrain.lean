import Rule30.WatchHeadCarry
import Rule30.TransitFrontRays

/-!
A new train with one launch per visit of address i traverses
exactly the old addresses from i onward. Its count is unbounded
and every requested precision can be read from the current row.
-/
namespace Rule30.Transit.Junction
open Ruler
open HeadContact (Train Reaches Stops probe write digit)

def train (e : Train) (i : Nat) : Train where
  seed := e.seed
  site := e.site
  period := e.spacing i
  active := e.positive _
  start := e.start
  ready := e.reset _

def day (e : Train) (i n : Nat) := e.spacing i*n
def launch (e : Train) (i n : Nat) := day e i (n+1)

variable (e : Train) (i : Nat)

theorem rays : Front.Rays e.seed e.period e.ray := by
  intro k
  have h := e.armed k 1
  have v := e.value k 1
  rw [Nat.mul_one,Train.phase] at h v
  refine ⟨?_,h⟩
  have a := (e.bounds k).1
  rw [v,e.start.2 _ (by unfold Train.ray;omega)]
  decide

theorem sameRay (k : Nat) : (train e i).ray k=e.ray (i+k) := by
  have a := rays (train e i) k
  have b := rays e (i+k)
  rw [show (train e i).period*2^k=e.period*2^(i+k) by
    simp only [train,Train.spacing,Nat.pow_add,Nat.mul_assoc]] at a
  rcases Int.lt_trichotomy ((train e i).ray k) (e.ray (i+k)) with h|h|h
  · exact False.elim (b.1 (a.2 _ h))
  · exact h
  exact False.elim (a.1 (b.2 _ h))

theorem sameDistance (k : Nat) : (train e i).distance k=e.distance (i+k) := by
  have v := sameRay e i k
  unfold Train.ray at v
  rw [show (train e i).site=e.site by rfl] at v
  omega

theorem start (n : Nat) : frame e.seed (day e i n)=(train e i).phase n := rfl

theorem released (n : Nat) : frame e.seed (launch e i n)=(train e i).install n :=
  start e i _

theorem decode (n m : Nat) :
    (train e i).count (frame e.seed (day e i n)) m=n%2^m := by
  rw [start,Train.decode]

theorem whole (n k : Nat) :
    frame (frame e.seed (day e i n)) (day e i k)=frame e.seed (day e i (n+k)) := by
  rw [← add,day,day,day,Nat.mul_add]

theorem reached (n l : Nat) :
    Reaches (frame e.seed (launch e i n)) e.site (e.distance (i+l)) ↔ 2^l ∣ n+1 := by
  rw [released,← sameDistance]
  exact (train e i).scheduled (n+1) l

theorem visit {n l : Nat} (h : 2^l ∣ n+1) :
    let x := frame e.seed (launch e i n)
    x (e.ray (i+l))= !digit n l ∧ probe x e.site (e.distance (i+l))= !digit n l ∧
      write x e.site (e.distance (i+l))= !digit (n+1) l := by
  have q := (train e i).visit (n:=n) (i:=l) (((train e i).scheduled (n+1) l).mpr h)
  rw [← released,sameRay,sameDistance] at q
  exact q

theorem memory (n : Nat) :
    ∃ l, Stops (frame e.seed (launch e i n)) e.site (e.distance (i+l)) ∧
      (∀ k, Reaches (frame e.seed (launch e i n)) e.site (e.distance (i+k)) ↔ k≤l) ∧
      n%2^(l+1)=2^l-1 ∧ (n+1)%2^(l+1)=2^l ∧ n/2^(l+1)=(n+1)/2^(l+1) := by
  rw [released]
  simp only [← sameDistance e i]
  exact (train e i).ripple n

theorem shared {n l : Nat} (h : 2^l ∣ n+1) :
    launch e i n=launch e (i+l) (n/2^l) := by
  have pos := Nat.two_pow_pos l
  have eq : n+1=2^l*(n/2^l+1) := by
    obtain ⟨m,q⟩ := h
    have zero : (n+1)/2^l=m := by rw [q,Nat.mul_div_cancel_left _ pos]
    have r : (n+1)%2^l=0 := Nat.mod_eq_zero_of_dvd ⟨m,q⟩
    rw [q]
    have step : (n+1)/2^l=n/2^l+1 := by
      have t := Nat.div_add_mod (n+1) (2^l)
      rw [r,Nat.add_zero] at t
      have l0 := Nat.div_add_mod n (2^l)
      have ll := Nat.mod_lt n pos
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [Nat.mul_add,Nat.mul_one,t]
      have u : n%2^l+1=2^l := by
        have a : (n%2^l+1)%2^l=0 := by rw [Nat.mod_add_mod,r]
        by_cases b : n%2^l+1<2^l
        · rw [Nat.mod_eq_of_lt b] at a;omega
        omega
      omega
    rw [← step,zero]
  rw [launch,launch,day,day,eq,Train.spacing,Train.spacing,Nat.pow_add,
    Nat.mul_assoc,← Nat.mul_assoc (2^i),← Nat.mul_assoc e.period]

end Rule30.Transit.Junction
