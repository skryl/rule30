import Rule30.Ruler
import Rule30.TransitDegree

/-!
A two-ray extension of a periodic tail, in physical coordinates.
Apply the time-difference argument from Transit.Dyadic directly to
an arbitrary row with a returning right tail. A bound on the time
degree of the first ray lets two more rays return per clock doubling.
-/
namespace Rule30.RayPeriod
open Ruler Transit.Time

def ray (x : Row) (j : Int) : Line := fun t => frame x t j

theorem update (x : Row) (j : Int) :
    change (ray x j)=join (ray x (j+1)) (ray x (j+2)) := by
  funext t
  simp only [change,ray,frame,run,step,localRule,join]
  rw [show j+↑(t+1:Nat)-1=j+↑t by omega,
    show j+↑(t+1:Nat)+1=j+2+↑t by omega,
    show j+↑(t+1:Nat)=j+1+↑t by omega]
  exact (show ∀ a b : Bool, ((a ^^ b) ^^ a)=b by decide) _ _

structure Tail (x : Row) (p : Int) (h reserve : Nat) : Prop where
  returns : ∀ j≥p, Repeat (ray x j) (2^h)
  first : ∃ d, d+reserve<2^h ∧ Degree (ray x p) d

variable {x : Row} {p : Int} {h r : Nat}

theorem periodic (u : ∀ j≥p, frame x (2^h) j=x j) :
    ∀ j≥p, Repeat (ray x j) (2^h) := by
  intro j hj t
  rw [ray,ray,Nat.add_comm,add]
  exact same u t j hj

theorem Tail.pair (a : Tail x p h (r+1)) : Tail x (p-2) (h+1) r := by
  have high := a.returns p (by omega)
  have low : Degree (ray x (p-1)) (2^h) := by
    have z := (high.or (a.returns (p+1) (by omega))).cap
    rw [← show change (ray x (p-1))=join (ray x p) (ray x (p+1)) by
      rw [update,show p-1+1=p by omega,show p-1+2=p+1 by omega]] at z
    have w := z.up
    rw [show 2^h-1+1=2^h by have := Nat.two_pow_pos h;omega] at w
    exact w
  obtain ⟨d,l,e⟩ := a.first
  have w : Degree (ray x (p-2)) (2^h+d+1) := by
    apply Degree.up
    rw [update,show p-2+1=p-1 by omega,show p-2+2=p by omega]
    exact low.or e
  refine ⟨?_,_,by rw [Nat.pow_succ];omega,w⟩
  intro j hj
  by_cases k : j=p-2
  · rw [k]
    exact w.period (by rw [Nat.pow_succ];omega)
  by_cases q : j=p-1
  · rw [q]
    exact low.period (by rw [Nat.pow_succ];omega)
  intro t
  have u := a.returns j (by omega)
  rw [Nat.pow_succ,Nat.mul_two,← Nat.add_assoc,u,u]

theorem Tail.pairs (k : Nat) (a : Tail x p h (r+k)) :
    Tail x (p-2*k) (h+k) r := by
  induction k generalizing p h with
  | zero => simpa using a
  | succ k ih =>
    rw [show r+(k+1)=r+k+1 by omega] at a
    have q := ih a.pair
    rwa [show p-2-2*↑k=p-2*↑(k+1:Nat) by omega,show h+1+k=h+(k+1) by omega] at q

/-- A blank right half-line. To return 2k cells, k+g clock
bits suffice for any g such that k is strictly below 2^g. -/
theorem blank (e : ∀ j≥p, x j=false) (k g : Nat) (small : k<2^g)
    (t : Nat) (j : Int) (hj : p-2*k≤j) :
    frame x (t+2^(g+k)) j=frame x t j := by
  have b (i : Int) (hi : p≤i) (u : Nat) : ray x i u=false := by
    induction u generalizing i with
    | zero => rw [ray,origin,e _ hi]
    | succ u ih =>
      have f := congrFun (update x i) u
      rw [change,join,ih i hi,ih _ (by omega),ih _ (by omega)] at f
      simpa using f
  have a : Tail x p g (0+k) := by
    refine ⟨fun i hi u => (b i hi _).trans (b i hi _).symm,0,by omega,?_⟩
    intro u
    simp only [diff,change,b p (Int.le_refl _),Bool.xor_self]
  exact (Tail.pairs k a).returns j hj t

end Rule30.RayPeriod
