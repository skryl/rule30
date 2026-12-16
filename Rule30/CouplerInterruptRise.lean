import Rule30.CouplerInterruptSharp
import Rule30.CouplerInterruptRiseTable

/-! Both polarities of single-cell interrupt when two cycles remain.
One site starts low and the next starts high. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open Ancestry Plan.Packed

def alternatives : List Nat :=
  [0x4720e583e1352db3117866bfd8a529c,0x70976583e1352db3117866bfd8a529c]

def raised (x : Row) (d : Int) : Row := fun i => if i=d+105 then true else x i

variable {x : Row} {d : Int}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem finalPair : ∀ w∈(catalog 31).words, ∀ z∈[0,1,2,3],
    (pull w 134 z >>> 1)%2^123∈alternatives := by decide +kernel

theorem Two.alternatives (h : Two x d) :
    ∃ v∈Interrupt.alternatives, Has x (d+1) 123 v := by
  have f (i : Nat) (e : i≤31) : (catalog i).holds (run x (32-i)) d := by
    induction i with
    | zero => exact h.initial
    | succ i ih =>
      have u := ih (by omega)
      rw [show 32-i=32-(i+1)+1 by omega,run] at u
      exact Band.back (audit ⟨i,by omega⟩) u
  obtain ⟨w,g,p⟩ := f 31 (by decide)
  change Has (step x) (d+1) 134 w at p
  obtain ⟨z,v,r⟩ := tailPair x (d+↑(134:Nat))
  refine ⟨_,finalPair w g z v,?_⟩
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    Nat.testBit_shiftRight,reconstruct p r _ (by omega)]
  congr 1
  omega

theorem Two.low (h : Two x d) : x (d+105)=false := by
  have g := h.common 11 (by decide)
  rw [show d+94+↑(11:Nat)=d+105 by omega] at g
  exact g.symm.trans (by decide)

private theorem accepts : ∀ w∈alternatives, w.testBit 0=false ∧
    ∀ z∈[0,1,2,3],
    raisedStart.accepts (evolve (join 1 2 1 (join 1 123 (w ||| 2^104) z)) 2)=true :=
  by decide +kernel

theorem Two.ready (h : Two x d) :
    trace (raised x d) d 0 2 ∧ raisedStart.holds (run (raised x d) 2) d := by
  obtain ⟨w,v,f⟩ := h.alternatives
  have e := accepts w v
  let y := raised x d
  have l : Lower y d 0 := by
    intro i
    rw [show y=raised x d by rfl,raised,if_neg (by omega),h.next.lower]
  have g : Has y (d+1) 123 (w ||| 2^104) := by
    intro i hi
    rw [Nat.testBit_or,Nat.testBit_two_pow,f i hi]
    by_cases u : 104=i
    · rw [decide_eq_true u,show y=raised x d by rfl,raised,if_pos (by omega)]
      simp
    rw [decide_eq_false u,show y=raised x d by rfl,raised,if_neg (by omega)]
    simp
  have a0 : ¬hit y d := by
    have u := g 0 (by decide)
    rw [Nat.testBit_or,e.1,Int.natCast_zero,Int.add_zero] at u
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
  obtain ⟨z,hz,u⟩ := tailPair y (d+1+↑(123:Nat))
  have p := g.append u
  rw [show d+1=d-1+↑(2:Nat) by omega] at p
  have q := (s.append p).after (m:=raisedStart.width) 2 (by decide)
  rw [show d-1+↑(2:Nat)=d+1 by omega] at q
  have m := e.2 z hz
  rw [Stage.accepts,List.any_eq_true] at m
  obtain ⟨k,hk,b⟩ := m
  refine ⟨k,hk,?_⟩
  intro i hi
  rw [beq_iff_eq.mp b,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact q i hi

theorem Two.rise (h : Two x d) :
    trace (raised x d) d 0 323 ∧ Pulse (run (raised x d) 323) d := by
  obtain ⟨l,m⟩ := h.ready
  have g := verified l.2 m rose
  rw [risingLength] at g
  rw [show 323=2+321 by decide,run_add]
  refine ⟨⟨?_,?_⟩,g.1.2.phase (by decide),g.2⟩
  · intro i hi
    by_cases a : i<2
    · exact l.1 _ a
    rw [show i=2+(i-2) by omega,run_add,←Nat.add_assoc]
    exact g.1.1 _ (by omega)
  rw [run_add]
  exact g.1.2

theorem Two.report (h : Two x d) (n : Nat) :
    First (raised x d) (d-41*↑n) (323+129*n) ∧
    Pulse (run (raised x d) (323+129*n)) (d-41*↑n) :=
  deliver h.rise.1 h.rise.2 n

end Interrupt
end Rule30.Coupler
