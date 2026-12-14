import Rule30.Quad.GliderStage

/-!
Reuse the adaptive light-cone bound at a record edge. At a full
boundary we check both rays. At the command–target seam the lower
record sees only the first ray and the disjunction of the first two.
The same proof permits either comparison.
-/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

variable {j : Int} {x : Row} {a n r t m b : Nat} {view : Nat → Nat}

def Trace (view : Nat → Nat) (x : Row) (j : Int) (r t : Nat) :=
  ∀ s<t,∃ v : Fin 4, Has (frame x s) j 2 v.val ∧
    view v.val=view (sync (r+s))

theorem Trace.append (h : Trace view x j r t) (k : Trace view (frame x t) j (r+t) m) :
    Trace view x j r (t+m) := by
  intro s hs
  by_cases u : s<t
  · exact h s u
  rw [show s=t+(s-t) by omega,add,←Nat.add_assoc]
  exact k _ (by omega)

def matchesSync (view : Nat → Nat) (a r : Nat) : Nat → Bool
  | 0 => true
  | t+1 => view (a &&& 3) == view (sync r) && matchesSync view (update 1 a) (r+1) t

private theorem quietCheck (h : Has x j n a) (fits : 2*t≤n)
    (ok : matchesSync view a r t=true) : Trace view x j r t := by
  induction t generalizing n a r x with
  | zero => exact fun _ lt => by omega
  | succ t ih =>
    rw [matchesSync,Bool.and_eq_true,beq_iff_eq] at ok
    intro s hs
    cases s with
    | zero =>
      rw [origin,Nat.add_zero]
      refine ⟨⟨a &&& 3,Nat.lt_succ_of_le Nat.and_le_right⟩,?_,ok.1⟩
      intro i hi
      rw [Nat.testBit_and,show (3:Nat).testBit i=true by
        rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> decide]
      simpa only [Bool.and_true] using h i (by omega)
    | succ s =>
      rw [show s+1=1+s by omega,add,←Nat.add_assoc]
      exact ih (after h 1 (m:=n-2) (by omega)) (by omega) ok.2 _ (by omega)

def traverse (view : Nat → Nat) (m b : Nat) (r n a : Nat) : Hops → Bool
  | [] => decide (m≤n) && agree m a b
  | (s,k)::l =>
    safe n a s k && matchesSync view a r s &&
      traverse view m b (r+s) (n-2*s+k) (evolve (a &&& ones n) s) l

theorem traversed {l : Hops} (h : Has x j n a) (ok : traverse view m b r n a l=true) :
    Trace view x j r (ticks l) ∧ Has (frame x (ticks l)) j m b := by
  induction l generalizing r n a x with
  | nil =>
    rw [traverse,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ticks,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons e l ih =>
    rcases e with ⟨t,k⟩
    rw [traverse,Bool.and_eq_true,Bool.and_eq_true] at ok
    have part := ih (extend h ok.1.1) ok.2
    have fits : 2*t≤n := by
      have c := ok.1.1
      rw [safe,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1
    rw [ticks,add]
    exact ⟨(quietCheck h fits ok.1.2).append part.1,part.2⟩

def walk := traverse id

theorem walked {l : Hops} (h : Has x j n a) (ok : walk m b r n a l=true) :
    Clear x j r (ticks l) ∧ Has (frame x (ticks l)) j m b := by
  have u := traversed h ok
  refine ⟨?_,u.2⟩
  intro s hs
  obtain ⟨v,hv,eq⟩ := u.1 s hs
  change v.val=sync (r+s) at eq
  rwa [←eq]

end Rule30.Quad.Glider.Transfer
