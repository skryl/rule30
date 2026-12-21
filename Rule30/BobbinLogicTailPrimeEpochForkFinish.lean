import Rule30.BobbinLogicTailPrimeEpochForkMachine

/-!
The only exteriors are the fixed western carrier and eastern zeros.
The finite instruction list leaves the control and output in the
protected register at the actual final boundary. Its rising sequence
of periods continues without any intervention.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Script
open TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Rule30.Pulse.Five (Formula)
open Registers

variable {α : Type}

theorem finite (r : Formula α) (p : List Instruction) (v : α → Bool) (u : Bool) :
    Tail (input r p v u) (time r p) 2 ∧
    (∀j : Int,57-West.delta r<j → input r p v u j=false) := by
  refine ⟨?_,fun j l => West.far r 65 (target p u) v j l⟩
  rw [←Nat.zero_add (time r p)]
  apply recover
  intro k _
  rw [edge,show 2+time r p=0+3*(16*West.count r+142+56*p.length) by
    unfold time West.start ticks;omega,period]
  exact (seed (terminal r p v u)).left _ (by omega)

theorem completed (r : Formula α) (p : List Instruction) (i : Instruction)
    (v : α → Bool) (u : Bool) :
    let b := eval u (p++[i]) (r.eval v)
    Holds (ray (input r (p++[i]) v u) (time r (p++[i]))) 122 (state b (i.write u b)) := by
  apply restart (terminal r (p++[i]) v u)
  have e := (execute r p i [] v u).2.2
  rw [show time r (p++[i])=time r p+168 by
    unfold time ticks;rw [List.length_append,List.length_singleton];omega,
    show eval u (p++[i]) (r.eval v)=i.update u (eval u p (r.eval v)) by
      rw [eval,List.foldl_append];rfl]
  exact e

theorem output (r : Formula α) (p : List Instruction) (i : Instruction)
    (v : α → Bool) (u : Bool) (k : Nat) :
    let b := eval u (p++[i]) (r.eval v)
    reading (input r (p++[i]) v u) (time r (p++[i])+6*k) b (value (i.write u b) k) := by
  apply report
  induction k with
  | zero => exact completed r p i v u
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Carrier.add,value]
    exact cycle ih

theorem hierarchy (r : Formula α) (p : List Instruction) (v : α → Bool) (u : Bool)
    (m after : Nat) (w : Arithmetic.Tape) :
    let x := input r p v u
    let n := time r p
    let c := eval u p (r.eval v)
    let pos := slot (ray x n)
    pos 0=9 ∧ pos 1=↑(address c) ∧ pos 2=↑(far c) ∧
    (∀i,pos i<pos (i+1)) ∧
    ∃q,after≤q ∧ ∀k j,j<m → ray x (n+3*(q+2^m*k)) (pos j)=w j := by
  have h := terminal r p v u
  obtain ⟨a,b,c,d⟩ := growing h m after w
  simp only [Carrier.add (input r p v u) (time r p)]
  exact ⟨a,b,third h,c,d⟩

end Script
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
