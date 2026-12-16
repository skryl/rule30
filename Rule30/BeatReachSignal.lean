import Rule30.BeatReachSeal

namespace Rule30.Coupler.Beat.Reach
open Center.Reverse (word short)
open Center.Masks (repeatBlock repeat_bit full full_bit pre pre_step)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 262144
set_option Elab.async false

variable {z : Row} {a : Int} {j t k n : Nat}

/-! Each additional group of eight tests forces another ten
eastern cells into the periodic domain after a 15-tick shift.
The exterior beyond the tests is never assumed periodic. -/

theorem expand (h : Ready z a) (g : Through z a (8*k+(n+1))) :
    Ready (run z (15*k)) (a+10*↑k) ∧ Through (run z (15*k)) (a+10*↑k) (n+1) := by
  induction k generalizing n with
  | zero => simpa [run] using And.intro h g
  | succ k ih =>
    have u : Through z a (8*k+(8+n+1)) := fun j l=>g j (by omega)
    obtain ⟨b,c⟩ := ih u
    rw [Nat.mul_succ,run_add,show a+10*↑(k+1:Nat)=a+10*↑k+10 by omega]
    exact ⟨aligned b (fun j l=>c j (by omega)),
      pass b (fun j l=>c j (by omega))⟩

theorem domain (h : Ready z a) (g : Through z a (8*k+(n+1))) (l : t<8*(n+1))
    (i : Int) (d : i≤a+10*↑k+1) : run z (15*k+t) i=clock a (15*k+t) i := by
  obtain ⟨b,c⟩ := expand h g
  rw [run_add,left b c l i d,clock,clock]
  exact same (by omega)

theorem respond (h : Ready z a) (l : 15*k≤t) (i : Int) (d : i≤a+10*↑k+1)
    (e : run z t i≠clock a t i) :
    ∃s : Nat,s≤t+49*k+8 ∧ FirstPair z (a-1) s := by
  let n := (t-15*k)/8
  have u : ∃j,j<8*k+(n+1) ∧ Low z a j := by
    apply Classical.byContradiction
    intro b
    have r := domain (k:=k) (n:=n) h (fun j p q=>b ⟨j,p,q⟩)
      (t:=t-15*k) (by unfold n;omega) i d
    rw [Nat.add_sub_of_le l] at r
    exact e r
  obtain ⟨j,b,c⟩ := u
  obtain ⟨m,le,f⟩ := earlier c
  exact ⟨8*(m+1),by unfold n at b;omega,timed h f⟩

end Rule30.Coupler.Beat.Reach
