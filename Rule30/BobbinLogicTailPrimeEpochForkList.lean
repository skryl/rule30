import Rule30.BobbinLogicTailPrimeEpochForkEffect

/-!
Any finite sequence of instructions can be executed with a fixed
duration per instruction. The accumulator present at the end of
a packet is the input used in the next one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Script
open Rule30.Commands (Op)

def compile (u : Bool) (p : List Instruction) : List Op :=
  p.flatMap (fun i => packet i u)

def eval (u : Bool) (p : List Instruction) (c : Bool) :=
  p.foldl (fun x i => i.update u x) c

def ticks (p : List Instruction) := 168*p.length

variable {x : Row} {u : Bool} {i : Instruction} {p r : List Instruction}

theorem compile.length (u : Bool) (p : List Instruction) :
    (compile u p).length=ticks p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [compile,List.flatMap_cons,List.length_append,packet.length,←compile,ih,
      ticks,ticks,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem compile.add (u : Bool) (p r : List Instruction) :
    compile u (p++r)=compile u p++compile u r := List.flatMap_append ..

theorem live (h : Active x (compile u p)) : ray x (ticks p) 65=eval u p (x 65) := by
  induction p generalizing x with
  | nil => rw [show ticks []=0 by rfl,Transit.Wake.start];rfl
  | cons i p ih =>
    change Active x (packet i u++compile u p) at h
    obtain ⟨left,right⟩ := h.split
    rw [packet.length] at right
    have e := (effect left).2.values.1
    rw [show ticks (i::p)=168+ticks p by unfold ticks;rw [List.length_cons];omega,
      Carrier.add,ih right,e]
    rfl

theorem at_prefix (h : Active x (compile u (p++i::r))) :
    let n := ticks p
    let c := eval u p (x 65)
    let b := i.update u c
    let d := i.write u b
    ray x n 65=c ∧ Fired (ray x (n+156)) b d ∧ Seen (ray x (n+168)) b d := by
  rw [compile.add] at h
  obtain ⟨a,g⟩ := h.split
  rw [compile.length] at g
  change Active _ (packet i u++compile u r) at g
  have z := effect g.split.1
  rw [live a,←Carrier.add,←Carrier.add] at z
  exact ⟨live a,z⟩

theorem restart {b c : Bool} (l : Holds x 66 (control c)) (s : Seen x c b) :
    Holds x 122 (state c b) := by
  refine ⟨l.west,?_⟩
  intro j k
  by_cases h : 65≤j
  · exact s j h k
  have m : ∀ (a d : Bool) (i : Fin 65),
      (control a).testBit i.val=(state a d).testBit i.val := by decide +kernel
  exact (l.known _ (by omega)).trans (m _ _ ⟨j,by omega⟩)

end Script
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
