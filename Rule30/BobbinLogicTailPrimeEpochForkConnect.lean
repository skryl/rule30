import Rule30.BobbinLogicTailPrimeEpochForkVisit
import Rule30.BobbinLogicTailPrimeEpochForkFinish

/-!
The same bank accepts the literal multiplexer, a computed formula
and an independent operand, or the final output of any nonempty
instruction list. In these layouts the high phase is acquired from
the physical orbit. No initialization of that phase is assumed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Bank
open Rule30.Pulse.Five (Formula)
open TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Indexed

variable {α : Type}

theorem literal (c a b : Bool) (east : Nat → Bool) :
    let x := row (program c a b) east
    ∃e,∀k,Visit (ray x (108+delay+6*k)) c (count (pick c a b) e k).1
      (count (pick c a b) e k).2 := by
  have g := selects (c:=c) (a:=a) (b:=b) (installed _ east)
  obtain ⟨e,h⟩ := bank g
  exact ⟨e,fun k => by rw [Nat.add_assoc,Carrier.add];exact h k⟩

theorem formula (r : Formula α) (f : Gate.Function) (v : α → Bool) (a : Bool) :
    let c := r.eval v
    let d := f a c
    ∃e,∀k,Visit (ray (Gate.input r f v a) (Gate.time r+delay+6*k)) c
      (count d e k).1 (count d e k).2 := by
  have q := (Gate.contact r f v a).install
  rw [←Carrier.add,show pick (r.eval v) (f a false) (f a true)=f a (r.eval v) by
    cases r.eval v <;> rfl] at q
  obtain ⟨e,h⟩ := bank q
  exact ⟨e,fun k => by rw [Nat.add_assoc,Carrier.add];exact h k⟩

theorem independent (r : Formula α) (v : α → Bool) (a : Bool) :
    let x := Gate.input r (fun u _ => u) v a
    ∃e,∀k,Visit (ray x (Gate.time r+delay+6*k)) (r.eval v)
      (count a e k).1 (count a e k).2 :=
  formula r (fun u _ => u) v a

theorem script (r : Formula α) (p : List Script.Instruction) (i : Script.Instruction)
    (v : α → Bool) (u : Bool) :
    let x := Script.input r (p++[i]) v u
    let t := Script.time r (p++[i])
    let b := Script.eval u (p++[i]) (r.eval v)
    let d := i.write u b
    ∃e,∀k,Visit (ray x (t+delay+6*k)) b (count d e k).1 (count d e k).2 := by
  obtain ⟨e,h⟩ := bank (Script.completed r p i v u)
  exact ⟨e,fun k => by rw [Nat.add_assoc,Carrier.add];exact h k⟩

end Bank
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
