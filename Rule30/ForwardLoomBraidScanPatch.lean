import Rule30.ForwardLoomBraidScanCount

/-! An arbitrary finite interval of one Rule 110 step can be emitted
from a finite Rule 30 patch. The two exteriors are completely free. -/
namespace Rule30.ForwardLoom.Braid.Scan

def Contains (x : Row) (w : Nat → Bool) (n : Nat) :=
  ∀j : Int, -24*↑n≤j → j<7 → x j=patch w n j

theorem agrees {x : Row} {w : Nat → Bool} {n : Nat} (h : Contains x w n)
    (j : Int) (l : -24*↑n≤j) : x j=board w x j := by
  by_cases t : j<7
  · rw [h j l t,patch,Plan.finite,if_neg (by omega),board,Plan.seed,Plan.seed]
    simp [t]
  exact (exterior w x j (by omega)).symm

theorem embedded {x : Row} {w : Nat → Bool} {k n : Nat} (h : Contains x w n)
    (f : k<n) : run x (15*k+11) (site k-1)=rule110 (w k) (w (k+1)) (w (k+2)) := by
  rw [←fullRow w x k]
  apply light_cone
  intro j l _
  unfold site at l
  exact agrees h j (by omega)

theorem survivors {x : Row} {w : Nat → Bool} {k n : Nat} (h : Contains x w n)
    (f : k≤n) : Holds (atTurn x k) (w k) (w (k+1)) (w (k+2)) := by
  have u := ((stream w).runAll (w 0) (w 1) (w 2) x k).2
  rw [pair,pin] at u
  intro i l
  rw [u i l]
  apply light_cone
  intro j a _
  unfold site at a
  exact (agrees h j (by omega)).symm

def step110 (v : Row) (j : Int) := rule110 (v (j-1)) (v j) (v (j+1))
def fromSite (v : Row) (j : Int) (k : Nat) := v (j+↑k-1)

theorem interval {x v : Row} {j : Int} {k n : Nat} (h : Contains x (fromSite v j) n)
    (f : k<n) : run x (15*k+11) (site k-1)=step110 v (j+↑k) := by
  rw [embedded h f,step110]
  unfold fromSite
  congr 2 <;> omega

end Rule30.ForwardLoom.Braid.Scan
