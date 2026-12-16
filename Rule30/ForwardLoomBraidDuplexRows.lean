import Rule30.ForwardLoomBraidDuplexSeries

/-! The answer to input window k through k+2 appears inverted at
(12k+38, −9k−19). For input k through k+4 the depth-two answer
appears inverted at (12k+57, −9k−28). Both are actual orbit cells. -/
namespace Rule30.ForwardLoom.Braid.Duplex
open Scan (rule110 step110)

theorem first (p : Plan) (e : Row) (k : Nat) :
    run (board p e) (12*k+38) (site k-19)=(!rule110 (p k) (p (k+1)) (p (k+2))) := by
  have h := (observe p e (k+3)).2.1
  rw [show k+3+1=k+4 by omega,show k+3+2=k+1+4 by omega,
    show k+3+3=k+2+4 by omega,future,future,future,
    show 12*(k+3)+2=12*k+38 by omega,show site (k+3)+8=site k-19 by unfold site;omega] at h
  exact h

theorem second (p : Plan) (e : Row) (k : Nat) :
    run (board p e) (12*k+57) (site k-28)=
      (!twice (p k) (p (k+1)) (p (k+2)) (p (k+3)) (p (k+4))) := by
  have h := (observe p e (k+4)).2.2
  rw [show k+4+1=k+1+4 by omega,show k+4+2=k+2+4 by omega,
    show k+4+3=k+3+4 by omega,future,future,future,future,
    show 12*(k+4)+9=12*k+57 by omega,show site (k+4)+8=site k-28 by unfold site;omega] at h
  exact h

def patch (p : Plan) (n : Nat) : Row := fun j =>
  if j< -21*↑n then false else board p (fun _ => false) j

def Contains (x : Row) (p : Plan) (n : Nat) :=
  ∀j : Int, -21*↑n≤j → j<15 → x j=patch p n j

theorem agrees {x : Row} {p : Plan} {n : Nat} (h : Contains x p n)
    (j : Int) (l : -21*↑n≤j) : x j=board p x j := by
  by_cases t : j<15
  · rw [h j l t,patch,if_neg (by omega),board,board]
    simp [t]
  rw [board,if_neg (by omega),if_neg t]

theorem finiteFirst {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n) (u : k+3≤n) :
    run x (12*k+38) (site k-19)=(!rule110 (p k) (p (k+1)) (p (k+2))) := by
  rw [←first p x k]
  apply light_cone
  intro j l _
  unfold site at l
  exact agrees h j (by omega)

theorem finiteSecond {x : Row} {p : Plan} {k n : Nat} (h : Contains x p n) (u : k+5≤n) :
    run x (12*k+57) (site k-28)=
      (!twice (p k) (p (k+1)) (p (k+2)) (p (k+3)) (p (k+4))) := by
  rw [←second p x k]
  apply light_cone
  intro j l _
  unfold site at l
  exact agrees h j (by omega)

def start (v : Row) (j : Int) (k : Nat) := v (j+↑k-2)

theorem interval {x v : Row} {j : Int} {k n : Nat} (h : Contains x (start v j) n)
    (u : k+5≤n) :
    (!run x (12*k+57) (site k-28))=step110 (step110 v) (j+↑k) := by
  rw [finiteSecond h u,Bool.not_not]
  unfold twice step110 start
  congr 3 <;> omega

end Rule30.ForwardLoom.Braid.Duplex
