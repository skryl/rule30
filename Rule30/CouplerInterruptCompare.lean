import Rule30.CouplerInterruptCompareTable
import Rule30.Locality

/-! The natural value at site 122 is the complement of site 108.
Changing just 122 releases a packet. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open Ancestry Plan.Packed

variable {x : Row} {d : Int}

theorem Two.fork (h : Two x d) : fork2.holds x d := by
  have f (i : Nat) (e : i≤30) : (catalog i).holds (run x (32-i)) d := by
    induction i with
    | zero => exact h.initial
    | succ i ih =>
      have u := ih (by omega)
      rw [show 32-i=32-(i+1)+1 by omega,run] at u
      exact Band.back (audit ⟨i,by omega⟩) u
  have a : fork0.holds (step (step x)) d := f 30 (by decide)
  exact Band.back forkSecond (Band.back forkFirst a)

theorem Two.opposite (h : Two x d) : x (d+122)=(!x (d+108)) := by
  obtain ⟨w,e,f⟩ := h.alternatives
  have k : ∀ a∈Interrupt.alternatives, a.testBit 121=(!a.testBit 107) := by decide +kernel
  have r := k _ e
  rw [f 121 (by decide),f 107 (by decide),show d+1+↑(121:Nat)=d+122 by omega,
     show d+1+↑(107:Nat)=d+108 by omega] at r
  exact r

private theorem transfer : ∀ w∈fork2.words, ∀ z : Fin 16,
    compareStart.accepts
      (evolve (join 1 4 7 (join 1 143 (toggled w 122) z.val)) 4)=true :=
  by decide +kernel

theorem Two.before (h : Two x d) : trace (change x d 122) d 0 4 := by
  have l : Lower (change x d 122) d 0 := by
    intro i
    rw [change,if_neg (by omega),h.next.lower]
  have a : CanalClimb.Installed x d 2 := by
    rw [CanalClimb.Installed,show d+123*↑(2:Nat)=d+246 by omega]
    exact h
  have g : Quiet (change x d 122) d 4 := by
    intro i hi
    have same (j : Int) (e : j≤d+1) :
        run (change x d 122) i j=run x i j :=
      light_cone fun v _ u => if_neg (by omega)
    rw [hit,same _ (by omega),same _ (by omega)]
    simpa [hit] using a.dark 0 i (by omega)
  exact ⟨fun i e => ⟨wall l (fun u v => g u (by omega)),g i e⟩,wall l g⟩

theorem Two.impulse (h : Two x d) : compareStart.holds (run (change x d 122) 4) d := by
  obtain ⟨w,v,f⟩ := h.fork
  change Has x (d+1) 143 w at f
  let y := change x d 122
  have g : Has y (d+1) 143 (toggled w 122) := by
    intro i hi
    rw [toggled,Nat.testBit_xor,Nat.testBit_two_pow,f i hi]
    by_cases u : 122-1=i
    · rw [decide_eq_true u,show y=change x d 122 by rfl,change,if_pos (by omega)]
      simp
    rw [decide_eq_false u,show y=change x d 122 by rfl,change,if_neg (by omega)]
    simp
  have l : Lower y d 0 := (h.before.1 0 (by decide)).1
  have s : Has y (d-3) 4 7 := by
    intro i hi
    rw [show d-3+↑i=d-↑(3-i:Nat) by omega,l]
    have a : ∀ j : Fin 4, (7:Nat).testBit j.val=ground 0 (3-j.val) := by decide
    exact a ⟨i,hi⟩
  let u (i : Nat) := y (d+1+↑(143:Nat)+↑i)
  have z : Has y (d+1+↑(143:Nat)) 4 (pack u 4) := by
    intro i hi
    rw [pack_bit,decide_eq_true hi,Bool.true_and]
  have p := g.append z
  rw [show d+1=d-3+↑(4:Nat) by omega] at p
  have q := (s.append p).after (m:=compareStart.width) 4 (by decide)
  rw [show d-3+↑(4:Nat)=d+1 by omega] at q
  have m := transfer w v ⟨_,pack_lt u 4⟩
  rw [Stage.accepts,List.any_eq_true] at m
  obtain ⟨k,hk,b⟩ := m
  refine ⟨k,hk,?_⟩
  intro i hi
  rw [beq_iff_eq.mp b,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact q i hi

theorem Two.toggle (h : Two x d) :
    trace (change x d 122) d 0 401 ∧ Pulse (run (change x d 122) 401) d := by
  have l := h.before
  have g := verified l.2 h.impulse packet
  rw [compareLength] at g
  rw [show 401=4+397 by decide,run_add]
  refine ⟨⟨?_,?_⟩,g.1.2.phase (by decide),g.2⟩
  · intro i hi
    by_cases a : i<4
    · exact l.1 _ a
    rw [show i=4+(i-4) by omega,run_add,←Nat.add_assoc]
    exact g.1.1 _ (by omega)
  rw [run_add]
  exact g.1.2

end Interrupt
end Rule30.Coupler
