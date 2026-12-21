import Rule30.ComplexityBoundaryOrbit

/-!
An arbitrary recoding of the entry marker still has a restriction.
When two sufficiently long periodic runs overlap up to the same
physical tick, the downstream run must extend at least as far into
the past as the upstream one. Their clocks can be different.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Field.Lift.Border
variable {x : Row} {r w t l p q n i : Nat} {a b : Ray}

/-- Periods may be unrelated. Agreement for the sum of the periods suffices. -/
theorem overlap (h : Cycle a p) (v : 0<p) (g : Cycle b q) (u : 0<q)
    (e : Same a b (p+q)) : a=b := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases m : i<p+q
    · exact e i m
    obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt m)
    have f₁ : i=j+q+p := by omega
    have f₂ : i=j+p+q := by omega
    calc
      a i = a (j+q) := by rw [f₁,h]
      _ = b (j+q) := ih _ (by omega)
      _ = b j := g _
      _ = a j := (ih _ (by omega)).symm
      _ = a (j+p) := (h _).symm
      _ = b (j+p) := ih _ (by omega)
      _ = b i := by rw [f₂,g]

theorem during (s : l≤t+1) (u : Same (past x r t) a l) (w : Nat) :
    Same (past x (r+w) t) (send (atEnd x r t) a w) l := by
  intro i e
  exact ((measured x r t w i (by omega)).symm.trans (causal u _ w i e))

theorem propagate (s : l≤t+1) (e : n≤l)
    (check : ∀v,Same (send v a w) b n → send v a w=b)
    (h : Same (past x r t) a l) (g : Same (past x (r+w) t) b n) :
    Same (past x (r+w) t) b l := by
  have f := during s h w
  have c := check (atEnd x r t) (fun i k => (f i (by omega)).symm.trans (g i k))
  rwa [c] at f

theorem trains (s : l≤t+1) (e : p*2^w+q≤l)
    (h : Cycle a p) (v : 0<p) (g : Cycle b q) (u : 0<q)
    (first : Same (past x r t) a l)
    (last : Same (past x (r+w) t) b (p*2^w+q)) : Same (past x (r+w) t) b l :=
  propagate s e (fun y => overlap (periodic h y w) (Nat.mul_pos v (Nat.two_pow_pos _)) g u)
    first last

theorem qTrain (s : l≤t+1) (e : 47*w+22≤l)
    (first : Same (past x r t) clock l)
    (last : Same (past x (r+w) t) (fun i => clock (i+q)) (47*w+22)) :
    Same (past x (r+w) t) (fun i => clock (i+q)) l :=
  propagate s e (fun _ h => funext (lock h)) first last

end Field.Lift.Border
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
