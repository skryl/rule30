import Rule30.DoubleRelayDriftProgram
import Rule30.HiddenTileRestartGrowth

/-!
A physical progress indicator for the second loop. The right edge
of a western alternating half-line advances at least two sites in
nine ticks. Each controller passage therefore gives a fresh finite
threshold, detectable directly on the present row.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
open HiddenTile.Restart Ruler Packet

private theorem moves (t : Nat) (b : Int) (even : b%2=0)
    (h : ∀ j≤b, run Balance.basis t j=Balance.ink j) (n : Nat) :
    ∀ j≤b, run Balance.basis (t+n) j=Balance.ink j := by
  intro j hj
  have q : Bar Balance.basis t (j-n) b := fun k _ hk => h k hk
  exact q.move even n j (by omega) hj

theorem west (t : Nat) (j : Int) (hj : j< -35) :
    run Balance.basis t j=Balance.ink j := by
  have h : ∀ k≤ -36, run Balance.basis 0 k=Balance.ink k := by
    intro k hk
    rw [run,Balance.basis,if_pos (by omega)]
  simpa using moves 0 (-36) (by decide) h t j (by omega)

theorem grows (t u : Nat) (b : Int) (le : t+9≤u)
    (h : ∀ j<b, run Balance.basis t j=Balance.ink j) :
    ∀ j≤b, run Balance.basis u j=Balance.ink j := by
  let c := b-1-(b-1)%2
  have e : c%2=0 := by unfold c;omega
  have g : ∀ j≤c+2, run Balance.basis (t+9) j=Balance.ink j := by
    intro j hj
    have v : Bar Balance.basis t (j-11) c := by
      intro k _ hk
      exact h _ (by unfold c at *;omega)
    exact v.grow e (by omega) j (by omega) hj
  intro j hj
  have a := moves (t+9) (c+2) (by omega) g (u-(t+9)) j (by unfold c;omega)
  rwa [Nat.add_sub_of_le le] at a

theorem project (q t : Nat) (j : Int) :
    run Balance.basis (span q+t) (j+span q)=frame (base q) t (j-t) := by
  rw [base,←Ruler.add,frame]
  congr 1
  omega

private theorem top (q : Nat) :
    run Balance.basis (span q+12) (17+span q)=true := by
  have a := (clock q).1
  have v : Has (base q) (-2) 32 (word (turn q) (low (base q)) (high (base q))) := by
    intro i _
    rw [a _ (by omega),show ((-2:Int)+↑i+2).toNat=i by omega]
  have p := v.after (m:=8) 12 (by decide) 7 (by decide)
  rw [project]
  change run (base q) 12 17=true
  change _=run (base q) 12 17 at p
  rw [←p]
  cases turn q <;> cases low (base q) <;> cases high (base q) <;> decide +kernel

def point (i : Nat) : Int := -35+(i:Int)
def cut (q : Nat) :=
  Odometer.first (fun i => decide (run Balance.basis (span q+12) (point i)≠Balance.ink (point i)))
    (span q+52)

theorem threshold (q : Nat) :
    cut q≤span q+52 ∧
    (∀ j<point (cut q), run Balance.basis (span q+12) j=Balance.ink j) ∧
    run Balance.basis (span q+12) (point (cut q))≠Balance.ink (point (cut q)) := by
  let f := fun i => decide (run Balance.basis (span q+12) (point i)≠Balance.ink (point i))
  obtain ⟨a,b,c⟩ := Odometer.first_spec f (span q+52)
  change f (cut q)=false → cut q=span q+52 at c
  refine ⟨a,?_,?_⟩
  · intro j hj
    by_cases w : j< -35
    · exact west _ _ w
    have v : f (j+35).toNat=false := b _ (by change (j+35).toNat<cut q;unfold point at hj;omega)
    simp only [f,show point (j+35).toNat=j by unfold point;omega] at v
    simpa using v
  intro e
  have h := c (by simp [f,e])
  rw [h,show point (span q+52)=17+↑(span q) by unfold point;omega,top,Balance.ink,
      decide_eq_false (by unfold span;omega)] at e
  contradiction

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
