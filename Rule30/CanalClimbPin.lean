import Rule30.CanalClimbSeal
import Rule30.Locality

/-! A common strip for both outcomes. A single high travels west
through the blank part of the row. No part of the strip is recomputed
when the input changes. -/
namespace Rule30.CanalClimb.Return
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

def edge (n : Nat) : Int := 123*↑n
def pin (n : Nat) : Int := 139*↑n+135
def stock (n : Nat) := mount (fun _ => false) 0 n
def input (n : Nat) (v : Bool) : Row :=
  fun i => if i=pin n then v else stock n i

/-- In the positive case no assumptions are made farther east. -/
def On (x : Row) (n : Nat) :=
  (∀ j<pin n, x j=stock n j) ∧ x (pin n)=true

variable {x : Row} {n u : Nat} {j : Int}

private theorem zeros (t : Nat) (i : Int) : run (fun _ => false) t i=false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [run,step,ih,ih,ih];rfl

theorem clear (v : u≤16*n) (l : 107*↑n+93+↑u<j) :
    run (stock n) u j=false :=
  (stream (fun _ => false) 0 n _ v j (by omega)).trans (zeros _ _)

theorem untouched (n : Nat) : input n false=stock n := by
  funext j
  by_cases e : j=pin n
  · subst j
    rw [input,if_pos rfl]
    exact (clear (n:=n) (u:=0) (j:=pin n) (by omega) (by unfold pin;omega)).symm
  exact if_neg e

theorem raised (n : Nat) : On (input n true) n :=
  ⟨fun _ h => if_neg (by omega),if_pos rfl⟩

theorem On.same (h : On x n) (l : j+↑u<pin n) :
    run x u j=run (stock n) u j := light_cone fun i _ hi => h.1 i (by omega)

theorem On.travel (h : On x n) (v : u≤16*n) :
    run x u (pin n-↑u)=true := by
  induction u with
  | zero => simpa only [Int.natCast_zero,Int.sub_zero,run] using h.2
  | succ u ih =>
    rw [run,step,show pin n-↑(u+1:Nat)+1=pin n-↑u by omega,ih (by omega),
      h.same (by omega),h.same (by omega),
      clear (by omega) (by unfold pin;omega),clear (by omega) (by unfold pin;omega)]
    rfl

theorem finish (n : Nat) : run (stock n) (16*n)=lay (edge n) 0 base := by
  have m : (stage 0).At (run (stock n) (16*n)) (edge n) := by
    simpa only [Installed,Int.zero_add,edge,stock] using installed (fun _ => false) 0 n
  funext i
  by_cases a : i≤edge n
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=edge n-↑k := ⟨(edge n-i).toNat,by omega⟩
    rw [m.1,lower]
    rfl
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=edge n+1+↑k := ⟨(i-edge n-1).toNat,by omega⟩
  rw [upper]
  by_cases b : k<93
  · exact (m.2 _ b).symm
  rw [clear (by omega) (by unfold edge;omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : base<2^93)
    (Nat.pow_le_pow_right (by decide) (by omega : 93≤k)))).symm

theorem On.repaired (h : On x n) : Installed x 0 n := by
  unfold Installed
  rw [Int.zero_add]
  change (stage 0).At _ (edge n)
  constructor
  · intro i
    rw [h.same (by unfold edge pin; omega),finish,lower]
    rfl
  intro i hi
  change i<93 at hi
  rw [h.same (by unfold edge pin;omega),finish,upper]
  rfl

theorem On.receive (h : On x n) :
    Has (run x (16*n)) (edge n+1) 135 send := by
  intro i hi
  by_cases a : i<134
  · rw [h.same (by unfold edge pin;omega),finish,upper,send,Nat.testBit_or,
        Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬134≤i)]
    simp
  rw [show i=134 by omega,show edge n+1+↑(134:Nat)=pin n-↑(16*n:Nat) by
    unfold edge pin;omega,h.travel (by omega)]
  decide +kernel

theorem On.launch (h : On x n) :
    trace (run x (16*n)) (edge n) 0 349 ∧ Pulse (run x (16*n+349)) (edge n) := by
  have g := h.repaired
  unfold Installed at g
  rw [Int.zero_add] at g
  rw [run_add]
  exact high g.1 h.receive

end Rule30.CanalClimb.Return
