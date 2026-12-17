import Rule30.CounterBranchSite

/-!
A generated bit chooses two successive register addresses.
It changes writes at all higher digits, even under independent
choices of starting phase. The comparison at equal dates reaches
each fixed station. This is a separation of histories, not a halt.
-/
namespace Rule30.CounterBranch
open Carrier (ray)
open Recurrent.Station (Differs)
open CounterSpread (Split)

variable {x y : Row} {c d : Bool}

/-- The full experiment for two rows. -/
structure Response (x y : Row) (n : Nat) (j k : Int) : Prop where
  first : Slot x (delay n) j
  other : Slot y (delay n) k
  writes : ∃ u v : Nat, ∀ s≥u, ∀ t≥v, ∃ w : Nat, w<delay n ∧
    Write (ray x s) (ray y t) j k w ∧
    Write (ray x s) (ray y t) j k (w+delay n) ∧
    ray (ray x s) (w+delay n) j=(!ray (ray x s) w j)
  shared : ∃ u : Nat, ∀ t≥u, ∃ w : Nat, t≤w ∧ w<t+2*delay n ∧ Split x y (min j k) w
  station : ∀ s : Int, Differs x y s

theorem response (h : Routing x c) (g : Routing y d) (r : c≠d) (n : Nat) :
    ∃ j k : Int, (addr c:Int)+n<j ∧ (addr d:Int)+n<k ∧ Response x y n j k := by
  obtain ⟨j,l,a⟩ := h.chosen.unbounded (by decide) (n+1)
  obtain ⟨k,m,b⟩ := g.chosen.unbounded (by decide) (n+1)
  rw [show 6*2^(n+1)=delay n by rw [Nat.pow_succ',←Nat.mul_assoc];rfl] at a b
  exact ⟨j,k,by omega,by omega,a,b,h.forever g r a b,
    h.sameSite g r a b,h.station g r a b⟩

theorem installed (a b : Bool) : Routing (input a b) (a && b) :=
  ⟨(result a b).1,(result a b).2⟩

theorem independent (a b u v : Bool) (r : (a && b)≠(u && v)) (n : Nat) :
    ∃ j k : Int, (addr (a && b):Int)+n<j ∧ (addr (u && v):Int)+n<k ∧
      Response (input a b) (input u v) n j k :=
  response (installed a b) (installed u v) r n

theorem intervention (a b : Bool) (n : Nat) :
    let z := ray (input a b) 2
    ∃ j k : Int, (addr (a && b):Int)+n<j ∧ (addr (!(a && b)):Int)+n<k ∧
      Response z (Channel.flipAt z 64) n j k :=
  response ((installed a b).after 2)
    (d:=!(a && b)) ⟨(changed a b).1,(changed a b).2⟩ (by cases a <;> cases b <;> decide) n

end Rule30.CounterBranch
