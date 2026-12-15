import Rule30.CompassGrowthCounterRatesJointLate
import Rule30.TransitFrontRegister

/-!
An explicit dyadic register on the growing phase of the joint
two-counter trajectory. Sampling begins with a recurring marker.
The rightmost discrepancy is found by a bounded search.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
open Ruler (frame)
open Transit.Front (Rays)
open Queue.Flare (Base)
open Beacon (Marker Armed)

structure Source (x : Row) (n : Nat) (top : Int) : Prop where
  bounded : Beacon.edge n≤top
  blank : ∀ j>top,x j=false
  base : ∀ t : Nat, Base (run x t) (Queue.Flare.gate n) (18+39*↑((10+t)%11))
  marker : ∀ t : Nat, t%11=0 → Marker (run x t) n

variable {x : Row} {n : Nat} {top : Int}

theorem blank {z : Row} {m : Int} (h : ∀ j>m,z j=false) (t : Nat) :
    ∀ j>m+↑t, run z t j=false := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro j l
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

theorem source {z : Row} (h : Armed z n) (e : Beacon.edge n≤top) (f : ∀ j>top,z j=false) :
    Source (run z 10) n (top+10) := by
  refine ⟨by omega,blank f 10,?_,?_⟩
  · intro t;rw [←run_add];exact (h.live.protected h.held (10+t)).1
  intro t l;rw [←run_add];exact h.recurs (by omega)

def period (k : Nat) := 143*2^k

def change (x : Row) (top : Int) (k : Nat) (d : Nat) :=
  decide (frame x (period k) (top-↑d)≠x (top-↑d))

def width (n : Nat) (top : Int) (k : Nat) := (top-Beacon.edge n+↑(period k)).toNat

def ray (x : Row) (n : Nat) (top : Int) (k : Nat) :=
  top-↑(Odometer.first (change x top k) (width n top k))

theorem odd_front {d : Nat} {j : Int} (h : Rightmost (frame x d) x j) (m : Nat) :
    Rightmost (frame x ((2*m+1)*d)) x j := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have g := Ruler.front h d
    have f := Ruler.front ih (d+d)
    rw [←Ruler.add] at g f
    rw [show (2*(m+1)+1)*d=(2*m+1)*d+(d+d) by
      rw [show 2*(m+1)+1=(2*m+1)+2 by omega,Nat.add_mul,Nat.two_mul d]]
    have parity : ∀ a b c e : Bool,a≠b → b≠c → c≠e → a≠e := by decide
    exact ⟨parity _ _ _ _ f.1 g.1 h.1,
      fun i l => (f.2 i l).trans ((g.2 i l).trans (h.2 i l))⟩

namespace Source
variable (u : Source x n top)
include u

theorem witness (k : Nat) : change x top k (width n top k)=true := by
  have d : 0<period k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have l := u.bounded
  have e : top-↑(width n top k)=Beacon.edge n-↑(period k) := by unfold width;omega
  have a := (u.marker 0 rfl).base (Beacon.edge n-↑(period k)) (by omega)
  have f := u.marker (period k) (by unfold period;omega)
  rw [run,Queue.Flare.same (j:=124) (by unfold period;omega)] at a
  rw [change,e,frame,Int.sub_add_cancel,f.one,a]
  decide

theorem rays : Rays x 143 (ray x n top) := by
  intro k
  let v := change x top k
  let w := width n top k
  let i := Odometer.first v w
  obtain ⟨_,p,g⟩ := Odometer.first_spec v w
  have a : v i=true := by
    cases f : v i
    · rw [←f,show i=w from g f];exact u.witness _
    rfl
  refine ⟨of_decide_eq_true a,?_⟩
  intro j h
  by_cases b : top<j
  · rw [frame,Digits.blank u.blank _ _ (by omega),u.blank _ b]
  have l : (top-j).toNat<i := by change top-↑i<j at h;omega
  have d : change x top k (top-j).toNat=false := p _ l
  rw [change,show top-↑(top-j).toNat=j by omega,decide_eq_false_iff_not,Decidable.not_not] at d
  exact d

theorem unit : Rays x 1 (ray x n top) := by
  intro i
  rw [Nat.one_mul]
  have a := u.rays i
  have g : frame x (2^i) ≠ x := by
    intro h
    have e (k : Nat) : frame x (k*2^i)=x := by
      induction k with
      | zero => simp [Ruler.origin]
      | succ k ih => rw [Nat.succ_mul,Ruler.add,ih,h]
    exact a.1 (congrFun (e 143) _)
  have l (j : Int) (q : j>top) : frame x (2^i) j=x j := by
    rw [frame,Digits.blank u.blank _ _ (by omega),u.blank _ q]
  obtain ⟨j,d⟩ := exists_rightmost g l
  have p := (odd_front d 71).unique a
  exact p ▸ d

theorem range (k : Nat) :
    Beacon.edge n-↑(period k)≤ray x n top k ∧ ray x n top k≤top-↑k := by
  have l := u.bounded
  have f := (Odometer.first_spec (change x top k) (width n top k)).1
  have g := u.rays.upper k
  have d : ray x n top 0≤top := by unfold ray;omega
  refine ⟨?_,by omega⟩
  unfold ray width at *
  omega

end Source
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
