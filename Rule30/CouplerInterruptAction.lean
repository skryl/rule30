import Rule30.CouplerInterruptSupport
import Rule30.CouplerInterruptFlight

/-! A counterfactual edit at the beginning of the next repair. The
reference row may have arbitrary data beyond the constrained strip. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open Ancestry Plan.Packed

def change (x : Row) (d : Int) (j : Nat) : Row :=
  fun i => if i=d+↑j then !x i else x i

def toggled (w j : Nat) := w ^^^ 2^(j-1)

def enters (a : Stage) (j : Nat) :=
  decide (1<j) && decide (a.width=121) &&
    (layer 16).words.all fun w =>
      !(toggled w j).testBit 0 && [0,1,2,3].all fun z =>
        a.accepts (evolve (join 1 2 1 (join 1 121 (toggled w j) z)) 2)

theorem reaches : enters sendStart 106=true := by decide +kernel
theorem stops : enters shutStart 95=true := by decide +kernel

variable {x : Row} {d : Int} {a : Stage} {j : Nat}

theorem Continuation.enter (h : Continuation x d) (r : enters a j=true) :
    trace (change x d j) d 0 2 ∧ a.holds (run (change x d j) 2) d := by
  obtain ⟨w,v,f⟩ := h.support
  change Has x (d+1) 121 w at f
  rw [enters,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
      List.all_eq_true] at r
  have e := r.2 w v
  rw [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at e
  let y := change x d j
  have l : Lower y d 0 := by
    intro i
    rw [show y=change x d j by rfl,change,if_neg (by omega),h.lower]
  have g : Has y (d+1) 121 (toggled w j) := by
    intro i hi
    rw [toggled,Nat.testBit_xor,Nat.testBit_two_pow,f i hi]
    by_cases u : j-1=i
    · rw [decide_eq_true u,show y=change x d j by rfl,change,if_pos (by omega)]
      simp
    rw [decide_eq_false u,show y=change x d j by rfl,change,if_neg (by omega)]
    simp
  have a0 : ¬hit y d := by
    have u := g 0 (by decide)
    rw [e.1,Int.natCast_zero,Int.add_zero] at u
    exact fun b => Bool.false_ne_true (u.trans b.2)
  have a1 : ¬hit (step y) d :=
    fun b => Bool.false_ne_true (b.1.symm.trans (l.next a0).current)
  refine ⟨⟨?_,(l.next a0).next a1⟩,?_⟩
  · intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact ⟨l,a0⟩
    exact ⟨l.next a0,a1⟩
  have s : Has y (d-1) 2 1 := by
    intro i hi
    rw [show d-1+↑i=d-↑(1-i:Nat) by omega,l]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> decide
  obtain ⟨z,hz,u⟩ := tailPair y (d+1+↑(121:Nat))
  have p := g.append u
  rw [show d+1=d-1+↑(2:Nat) by omega] at p
  have q := (s.append p).after (m:=a.width) 2 (by omega)
  rw [show d-1+↑(2:Nat)=d+1 by omega] at q
  have m := e.2 z hz
  rw [Stage.accepts,List.any_eq_true] at m
  obtain ⟨k,hk,b⟩ := m
  refine ⟨k,hk,?_⟩
  intro i hi
  rw [beq_iff_eq.mp b,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact q i hi

end Interrupt
end Rule30.Coupler
