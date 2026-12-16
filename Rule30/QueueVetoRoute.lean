import Rule30.MovingLinkRelay

/-!
Verify a finite chain of clipped eastern prefixes. At the last
tick the output can be an arbitrary prescribed strip. At the first
tick the last bit may already be unknown.
-/
namespace Rule30.QueueVeto.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed
open MovingLink MovingLink.Relay

variable {x : Row} {b : Int} {w n t : Nat}

def route (n z : Nat) : Nat → Stage → List Stage → Bool
  | _,d,[] => decide (n≤d.width) && d.free.all fun u => agree n (d.val u) z
  | k,d,e::es => d.valid e k && route n z (k+1) e es

theorem travel {d : Stage} {ds : List Stage}
    (h : Lower x b t) (p : d.holds x b) (q : route n w t d ds=true) :
    trace x b t ds.length ∧ Has (run x ds.length) (b+1) n w := by
  induction ds generalizing x t d with
  | nil =>
    rw [route,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    obtain ⟨v,a,j⟩ := p
    exact ⟨⟨fun i k => by simp at k,h⟩,j.replace q.1 (q.2 v a)⟩
  | cons e es ih =>
    rw [route,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    obtain ⟨⟨u,l⟩,r⟩ := ih f k q.2
    rw [List.length_cons,show es.length+1=1+es.length by omega,run_add]
    refine ⟨⟨?_,?_⟩,r⟩
    · intro j hj
      cases j with
      | zero => exact ⟨h,a⟩
      | succ i =>
        rw [show i+1=1+i by omega,run_add,←Nat.add_assoc]
        exact u i (by omega)
    rw [←Nat.add_assoc,run_add]
    exact l

theorem extend {d : Stage} (h : Has x (b+1) n w) (m : n+1=d.width)
    (a : ∀ y : Bool, ∃ v∈d.free, agree d.width (join 1 n w y.toNat) (d.val v)=true) :
    d.holds x b := by
  let y := x (b+1+↑n)
  have literal : Has x (b+1+↑n) 1 y.toNat := by
    intro i l
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change y.toNat.testBit 0=y
    cases y <;> decide
  obtain ⟨v,u,k⟩ := a y
  exact ⟨v,u,(h.append literal).replace (Nat.le_of_eq m.symm) k⟩

theorem bridge (h : trace x b 3 53) (f : Has (run x 53) (b+1) (41+n)
    (join 1 41 0xbb3b07397b w)) : Loaded (run x 53) (b+41) n w := by
  obtain ⟨u,v⟩ := f.split
  constructor
  · intro i
    by_cases l : i<41
    · have a : ∀ i : Fin 41,
          (0xbb3b07397b:Nat).testBit (40-i.val)=ground 3 i.val := by decide +kernel
      rw [show b+41-↑i=b+1+↑(40-i:Nat) by omega,←u _ (by omega)]
      exact a ⟨i,l⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+41 := ⟨i-41,by omega⟩
    rw [show b+41-↑(j+41:Nat)=b-↑j by omega,h.2.phase (u:=4) (by decide),ground,ground,skew]
  rw [show b+41+1=b+1+↑(41:Nat) by omega]
  exact v

end Rule30.QueueVeto.Relay
