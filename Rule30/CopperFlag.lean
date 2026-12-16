import Rule30.CopperTape

/-! The addressed sender retains the initial and resulting tapes
on the standard Queue taps. It can be placed below any further
requested finite window of memory. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue (Panel launch limit)
open Siren (flag)

variable (p : Program) (j k : Nat) (u : Word)

def Safe (D : Nat) (b : Bool) :=
  let q := Queue.panel p
  let x := trialRow p j k u D b
  Contact p j k u D b ∧ Queue.cost p j b u≤D ∧
    Tape q x j (b::u) ∧
    Tape q (q.after x (Queue.cost p j b u)) (j+3) (u++Queue.production p j b)

theorem safeFlag (g : p.rules (Queue.phase p j)=flag)
    (h : limit (j+3) u+14≤k) (A : Nat)
    (a : Queue.cost p j true u≤A) :
    ∃ D, A≤D ∧ D<A+2^(k+1) ∧ ∀ b, Safe p j k u D b := by
  have small : j<k := by unfold limit at h;omega
  obtain ⟨w,z,c⟩ := bridge p j k u small A
  refine ⟨A+w,by omega,by omega,fun b => ⟨c b,?_,bodyRead p j k u _ b ?_,
      afterRead p j k u _ b ?_⟩⟩
  · have e : Queue.production p j true=flag := g
    cases b with
    | true => omega
    | false =>
      rw [Queue.cost,e,show Queue.body flag=2484 from rfl,
        show Queue.skip j true=2^j from rfl] at a
      rw [Queue.cost,show Queue.production p j false=[] from rfl,
        Queue.body,Nat.mul_zero,Nat.add_zero,
        show Queue.skip j false=2^j+2^(j+1) from rfl]
      have v := Nat.pow_le_pow_right (by decide : 0<2)
        (show j+1≤limit (j+3) u by unfold limit;omega)
      omega
  · rw [Queue.consLimit];omega
  have y : (Queue.production p j b).length≤4 := by
    cases b
    · exact Nat.zero_le _
    rw [show Queue.production p j true=flag from g];decide
  rw [limit,List.length_append]
  unfold limit at h
  omega

end Rule30.Copper
