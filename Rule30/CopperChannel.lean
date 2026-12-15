import Rule30.CopperFront

/-! At a deeper contact, a tap sends its bit westward
at full speed until a deeper one interferes. Interventions in
this file refer to separate runs beginning at the test tick. -/
namespace Rule30.Copper

open Rotor.Front.Pair.Compass
open Queue (Panel)

def flip (x : Row) (r : Int) : Row := fun i => if i=r then !x i else x i

def Strip (x : Row) (r : Int) (g : Nat) :=
  x (r-↑g)=true ∧ ∀ i, r-↑g<i → i<r → x i=false

def west (x : Row) (r : Int) (t : Nat) := run x t (r-↑t)

theorem channel {x : Row} {r : Int} {g : Nat} (h : Strip x r g)
    (t : Nat) (b : 2*t≤g) (p : 0<g) :
    west x r t=(decide (2*t=g) ^^ x r) ∧
    west (flip x r) r t=(!west x r t) := by
  by_cases e : t=0
  · subst t
    simp [west,run,flip,Nat.ne_of_lt p]
  let a := r-2*↑t
  have right : a+2*↑t=r := by unfold a;omega
  have f : x a=decide (2*t=g) := by
    by_cases c : 2*t=g
    · rw [decide_eq_true c,show a=r-↑g by unfold a;omega,h.1]
    rw [decide_eq_false c,h.2 _ (by unfold a;omega) (by unfold a;omega)]
  have z : ∀ i, a<i → i<a+2*↑t → x i=false :=
    fun i l u => h.2 _ (by unfold a at *;omega) (by omega)
  have v : ∀ i, a<i → i<a+2*↑t → flip x r i=false :=
    fun i l u => by rw [flip,if_neg (by omega),z i l u]
  rw [west,west,show r-↑t=a+↑t by unfold a;omega,
    HeadBoundary.clear (by omega) z,HeadBoundary.clear (by omega) v,right]
  cases c : x r <;> simp [flip,show a≠r by unfold a;omega,c,f]

theorem swept {x : Row} {r : Int} {g t : Nat} (p : 0<g)
    (a : x (r-↑g)=true) (b : ∀ i, r-↑g<i → i<r+2*↑t → x i=false) :
    Strip (run x t) (r+↑t) g := by
  have e (i : Int) (l : r-↑g≤i) (u : i<r) : run x t (i+↑t)=x i := by
    by_cases h : t=0
    · simp [h,run]
    rw [HeadBoundary.clear (by omega) (fun j m n => b j (by omega) (by omega)),
      b (i+2*↑t) (by omega) (by omega)]
    simp
  constructor
  · rw [show r+↑t-↑g=r-↑g+↑t by omega,e _ (by omega) (by omega),a]
  intro i l u
  rw [show i=i-↑t+↑t by omega,e _ (by omega) (by omega)]
  exact b _ (by omega) (by omega)

variable (q : Panel) (j l : Nat) {x : Row}

def depth := q.distance l-q.distance j

theorem path (h : q.touch x l) (a : j+2≤l) (t : Nat) (u : 2*t≤q.distance j) :
    Strip (run x t) (q.tap j+↑t) (depth q j l) := by
  have g := (reach q x j l h a).1
  have i := (q.geometry j).2.1
  have k := (q.geometry l).2.1
  apply swept (by unfold depth;omega)
  · rw [show q.tap j-↑(depth q j l)=q.tap l by unfold depth;omega]
    exact h.2
  intro m p n
  exact ((q.blank ..).mp h.1).2 m (by unfold depth at *;omega) (by omega)

end Rule30.Copper
