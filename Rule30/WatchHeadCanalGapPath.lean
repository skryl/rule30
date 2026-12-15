import Rule30.WatchHeadCanalGap
import Rule30.WatchHeadCanalCompareHistory

/-! The first eastern one travels one site per tick while the
western ray has not arrived. The proof never inspects its suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)
open Compare (Clear)

def Blank (x : Row) (k : Nat) := ∀ i : Int, 0<i → i≤↑k → x i=false

variable {k d n : Nat} {x : Row}

theorem Blank.moves (z : Blank x k) (w : x 0=false)
    (i : Int) (l : 0<i) (e : i≤↑k) : Rule30.step x i=x (i+1) := by
  have h : x (i-1)=false := by
    by_cases r : i-1=0
    · rw [r,w]
    exact z _ (by omega) (by omega)
  simp [Rule30.step,z i l e,h,localRule]

theorem travelsFor {R : Row → Nat → Prop}
    (low : ∀ {y r},R y (r+1) → y 0=false)
    (restart : ∀ {y r},R y (r+1) → y 1=false → R (Rule30.step y) r)
    (p : R x n) (z : Blank x k) (l : d≤n) (r : d≤k) :
    Clear x d ∧ R (run x d) (n-d) ∧ Blank (run x d) (k-d) ∧
    run x d (1+↑(k-d))=x (1+↑k) := by
  induction d with
  | zero => exact ⟨fun _ t => by omega,p,z,rfl⟩
  | succ d ih =>
    obtain ⟨a,b,c,e⟩ := ih (by omega) (by omega)
    rw [show n-d=n-(d+1)+1 by omega] at b
    have h := c.moves (low b)
    rw [run]
    refine ⟨?_,restart b (c 1 (by decide) (by omega)),?_,?_⟩

    · intro t g f
      rcases Nat.lt_or_eq_of_le (show t≤d by omega) with u|rfl
      · exact a t u f
      have y := ((atZero _).mp f).2
      rw [c _ (by omega) (by omega)] at y
      contradiction
    · intro i u v
      rw [h _ u (by omega),c _ (by omega) (by omega)]
    rw [h _ (by omega) (by omega),show (1:Int)+↑(k-(d+1))+1=1+↑(k-d) by omega,e]

theorem travels (p : Origin x n) (z : Blank x k) (l : d≤n) (r : d≤k) :
    Clear x d ∧ Origin (run x d) (n-d) ∧ Blank (run x d) (k-d) ∧
    run x d (1+↑(k-d))=x (1+↑k) :=
  travelsFor Origin.low Origin.restart p z l r

theorem pulse (p : Origin x n) (z : Blank x k) (l : k<n) (f : x (1+↑k)=true) :
    Watched.Control.First x k := by
  obtain ⟨a,b,_,e⟩ := travels (d:=k) p z (by omega) (by omega)
  rw [show n-k=n-(k+1)+1 by omega] at b
  rw [Nat.sub_self,Int.natCast_zero,Int.add_zero,f] at e
  exact ⟨(atZero _).mpr ⟨b.low,e⟩,a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
