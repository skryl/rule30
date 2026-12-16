import Rule30.BeatWakeFollow
import Rule30.CouplerBeatResponse

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! One discrepancy at a single time gives a quantitative
upper bound on the first alarm. No periodicity assumption is needed. -/

def sample (a b : Int) := 5*(b-a).toNat+27
def By (x : Row) (a b : Int) := ∃s : Nat,(s:Int)≤120*(b-a)+1152 ∧ FirstPair x (a-1) s

theorem moment (h : Ready x a) (v : a≤b)
    (g : ∃j≤↑(sample a b)+b,run x (sample a b) j≠clock a (sample a b) j) :
    By x a b := by
  obtain ⟨j,l,e⟩ := g
  have f : x≠clock a 0 := by intro y;rw [y,orbit] at e;exact e rfl
  obtain ⟨d,p,r⟩ := follow h f
  let t := sample a b
  let m := 3*(b-a).toNat+28
  have ct : (t:Int)=5*(b-a)+27 := by unfold t sample;omega
  have eq : (m:Int)=3*(b-a)+28 := by unfold m;omega
  have u : d t≤↑t+b := by
    apply Int.le_of_not_gt
    intro w
    apply e
    rw [(p t).1 j (by omega),clock]
    exact same (by omega)
  have z : cost x (-a) d t<1024 := by
    apply Nat.lt_of_not_ge
    intro q
    have y := (fast (t:=0) (n:=t) p (by simpa using q)).2
    rw [Nat.zero_add] at y
    omega
  have w : d (15*m)≤east a m+1 := by
    have g := (slow p z (15*m-t)).2
    rw [Nat.add_sub_of_le (by omega)] at g
    unfold east
    omega
  have f : run x (15*m) (d (15*m))≠clock a (15*m) (d (15*m)) := by
    rw [clock,show d (15*m)-a+10*↑(15*m:Nat)= -a+10*↑(15*m:Nat)+d (15*m) by omega]
    exact (p _).2
  obtain ⟨s,y,q⟩ := speed h (Nat.le_refl _) w f
  exact ⟨_,by split at y <;> omega,q⟩

end Rule30.Coupler.Beat.Wake
