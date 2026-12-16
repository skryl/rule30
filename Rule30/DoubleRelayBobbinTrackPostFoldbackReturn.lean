import Rule30.DoubleRelayBobbinTrackPostFoldbackBound
import Rule30.DoubleRelayBobbinTrackPostExterior

/-! For a return at two late dates, pay the older return bound
only for the difference in dates. The prefix is pulled back in
pairs of ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

def reserve (v : Nat) := v+1+2^(2*v)
def allowance (u v : Nat) := 36*(2^((u+1)/2)*reserve v)

variable {x : Row} {a p u v d : Nat}

theorem size (s : a+p≤reserve v) (u : Nat) :
    base a (3*p) u + period (3*p) u ≤ allowance u v := by
  have z := Nat.mul_le_mul_left (2^((u+1)/2)) s
  have y := bigger a u
  rw [Nat.left_distrib] at z
  unfold base allowance period at *
  rw [Nat.mul_left_comm (2^((u+1)/2)) 3 p]
  omega

theorem raised (f : finite (run x u) v) :
    ∃a p,0<p ∧ a+p≤reserve v ∧
        Exterior x (base a (3*p) u) (period (3*p) u) := by
  obtain ⟨a,p,l,s,h⟩ := f
  exact ⟨a,p,l,s,compressed h l⟩

theorem returned (l : 0<v) (h : d≤1)
    (e : ∀j : Int,j<0 → run x (u+v) (j-↑d)=run x u j) :
    ∃a p,0<p ∧ a+p≤reserve v ∧
        Exterior x (base a (3*p) u) (period (3*p) u) := by
  apply raised
  have s := returning (z:=run x u) (u:=0) l h (by
    intro j r
    rw [Nat.zero_add,←run_add]
    exact e j r)
  rwa [Nat.zero_add] at s

theorem budget (l : 0<v) (h : d≤1)
    (e : ∀j : Int,j<0 → run x (u+v) (j-↑d)=run x u j) :
    ∃a p,0<p ∧ a+p≤allowance u v ∧ Exterior x a p := by
  obtain ⟨a,p,w,s,g⟩ := returned l h e
  exact ⟨_,_,Nat.lt_of_lt_of_le (show 0<3*p by omega) (bigger _ _),size s u,g⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
