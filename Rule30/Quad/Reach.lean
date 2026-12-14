import Rule30.Quad.ReachAlarm

/-!
Every earlier record at a fixed round boundary has a diagnostic
connection to every sufficiently late ordinary detector reading.
There is one new difference at the record and a schedule that can
only suppress differences at sites strictly above 1. Such suppression
is an external test. This result does not claim that the one change
by itself flips all the later readings.
-/
namespace Rule30.Quad.Reach.Test
open Station (Ready)
open Compact (processor)
open Remote (tick State)
open Remote.Store (site)

variable {x : Row} {old : Bool} {s t u n m i w : Nat} {a r k : Int}

theorem fixed_input (h : Ready x processor old) (f : Top x r)
    (behind : k+1<r) (pos : 5≤k+↑s) (late : deadline r k s≤n*272+27) :
    ∃ l, Comparison x s (k+↑s) n l := by
  obtain ⟨d,lo,_,e⟩ := receiver (h.forever n)
  have z : Into x (n*272+d) 5 (tick n) := Into.delay (u:=n*272) e
  let v := turn r k s
  have normal : s≤v := by unfold v turn;omega
  let i := (k+↑v+1).toNat-4
  have e' : i+4=(k+↑v+1).toNat := by unfold i;omega
  have enough : v+cost (i+4)≤n*272+d := by
    rw [e']
    change deadline r k s≤_
    omega
  obtain ⟨u,hu,p⟩ := to_five h v i enough
  obtain ⟨y,hy,uy,j,hj,q⟩ := retreat x hu (5+↑i)
  obtain ⟨g,hg,m,hm,w⟩ := meet (k:=k) (q.thenPath p) (by omega) (by omega)
  have out : Outward x s (k+↑s) m g (k+↑g-↑m) := by
    refine spread f behind m hm ?_
    have := Nat.mul_le_mul_right (width r k) hm
    unfold v turn at hy
    omega
  exact result h pos (z.back ((outgoing out (by omega)).2.thenTest (along w (by decide))))

theorem from_record (h : State x w) (prior : i<m) :
    recorded x m i ∧ ∃ d, ∀ n≥d, ∃ l, Comparison x (m*272) (site m i) n l := by
  obtain ⟨r,lo,_,f⟩ := top h
  obtain ⟨old,v⟩ := h.ready
  let k : Int := 1-↑(tick i)
  let d := deadline r k (m*272)
  refine ⟨outward x prior,d,?_⟩
  intro n hn
  rw [show site m i=k+↑(m*272) by unfold site k;omega]
  refine fixed_input v f ?_ ?_ ?_
  · unfold k tick
    omega
  · unfold k tick
    omega
  change d≤n*272+27
  omega

/-- At one chosen observation row, each earlier record can be tested
against the same later stationary alarm. The comparison copies are
separate. -/
theorem all_records (h : State x w) (m : Nat) :
    ∃ d, ∀ n≥d, ∀ i<m, recorded x m i ∧
      ∃ l, Comparison x (m*272) (site m i) n l := by
  have aux (k : Nat) (hk : k≤m) : ∃ d, ∀ n≥d, ∀ i<k, recorded x m i ∧
      ∃ l, Comparison x (m*272) (site m i) n l := by
    induction k with
    | zero => exact ⟨0,fun _ _ _ he => by omega⟩
    | succ k ih =>
      obtain ⟨d,q⟩ := ih (by omega)
      obtain ⟨p,e,z⟩ := from_record h (show k<m by omega)
      refine ⟨max d e,?_⟩
      intro n hn i hi
      by_cases a : i=k
      · subst i
        exact ⟨p,z n (by omega)⟩
      exact q n (by omega) i (by omega)
  exact aux m (Nat.le_refl _)

theorem unbounded (h : State x w) (i s : Nat) (a : Int) :
    ∃ m, i<m ∧ s<m*272 ∧ a<site m i ∧ recorded x m i ∧
      ∃ d, ∀ n≥d, ∃ l, Comparison x (m*272) (site m i) n l := by
  let m := i+s+a.toNat+1
  have e : i<m := by unfold m;omega
  exact ⟨m,e,by unfold m;omega,by unfold site m tick;omega,from_record h e⟩

end Rule30.Quad.Reach.Test
