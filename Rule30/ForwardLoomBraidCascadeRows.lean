import Rule30.ForwardLoomBraidCascadeSeries

/-! A full two-layer online computation. For window i through i+4
the first results appear at ticks 13i+35, +48, +61. The second
result appears at tick 13i+65. No output decoding is needed. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Scan (rule110 step110)
open Duplex (twice)

theorem first (p : Plan) (e : Row) (k : Nat) :
    run (board p e) (13*k+35) (site k-19)=rule110 (p k) (p (k+1)) (p (k+2)) := by
  have h := (observe p e (k+2)).2.1
  rw [show k+2+3=k+5 by omega,show k+2+4=k+1+5 by omega,future,future,
    show 13*(k+2)+9=13*k+35 by omega,show site (k+2)+1=site k-19 by unfold site;omega] at h
  exact h

theorem second (p : Plan) (e : Row) (k : Nat) :
    run (board p e) (13*k+65) (site k-35)=
      twice (p k) (p (k+1)) (p (k+2)) (p (k+3)) (p (k+4)) := by
  have h := (observe p e (k+4)).2.2
  rw [show k+4+1=k+5 by omega,show k+4+2=k+1+5 by omega,
    show k+4+3=k+2+5 by omega,show k+4+4=k+3+5 by omega,future,future,future,future,
    show 13*(k+4)+13=13*k+65 by omega,show site (k+4)+5=site k-35 by unfold site;omega] at h
  exact h

def patch (p : Plan) (n : Nat) : Row := fun j =>
  if j< -23*↑n then false else board p (fun _ => false) j

def Contains (x : Row) (p : Plan) (n : Nat) :=
  ∀j : Int, -23*↑n≤j → j<15 → x j=patch p n j

theorem agrees {x : Row} {p : Plan} {n : Nat} (h : Contains x p n)
    (j : Int) (l : -23*↑n≤j) : x j=board p x j := by
  by_cases t : j<15
  · rw [h j l t,patch,if_neg (by omega),board,board]
    simp [t]
  rw [board,if_neg (by omega),if_neg t]

theorem finiteFirst {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n) (u : k+3≤n) :
    run x (13*k+35) (site k-19)=(rule110 (p k) (p (k+1)) (p (k+2))) := by
  rw [←first p x k]
  apply light_cone
  intro j l _
  unfold site at l
  exact agrees h j (by omega)

theorem finiteSecond {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n) (u : k+5≤n) :
    run x (13*k+65) (site k-35)=
      (twice (p k) (p (k+1)) (p (k+2)) (p (k+3)) (p (k+4))) := by
  rw [←second p x k]
  apply light_cone
  intro j l _
  unfold site at l
  exact agrees h j (by omega)

def start (v : Row) (j : Int) (k : Nat) := v (j+↑k-2)

theorem interval {x v : Row} {j : Int} {k n : Nat} (h : Contains x (start v j) n)
    (u : k+5≤n) :
    (run x (13*k+65) (site k-35))=step110 (step110 v) (j+↑k) := by
  rw [finiteSecond h u]
  unfold twice step110 start
  congr 3 <;> omega

end Rule30.ForwardLoom.Braid.Cascade
