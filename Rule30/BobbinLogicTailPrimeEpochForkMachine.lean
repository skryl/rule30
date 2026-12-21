import Rule30.BobbinLogicTailPrimeEpochForkList

/-!
Route the computed formula into the accumulator at a single fixed
date. At all later packet boundaries the accumulator and the chosen
destination are physical cells on that same orbit. After the last
instruction the lower prefix is restored.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Script
open TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Rule30.Pulse.Five (Formula)
open Rule30.Complexity

variable {α : Type}

def target (p : List Instruction) (u : Bool) : Row :=
  fun j => if j=65 then false else build (compile u p) Source.base j
def input (r : Formula α) (p : List Instruction) (v : α → Bool) (u : Bool) :=
  West.place r 65 (target p u) v
def time (r : Formula α) (p : List Instruction) := West.start r+ticks p

theorem pins (r : Formula α) (p : List Instruction) (j : Int) :
    (∃a : Positive.Pin α,∀v u,input r p v u j=Positive.load v a) ∨
    (∃f : Bool → Bool,∀v u,input r p v u j=f u) :=
  West.projection r (fun a => Transit.West.shift (target p a) (65-8)) (j+(8-65))

theorem enter_program (r : Formula α) (p : List Instruction) (v : α → Bool) (u : Bool) :
    let x := input r p v u
    ray x (West.start r) 65=r.eval v ∧ Active (ray x (West.start r)) (compile u p) ∧
    Agree 64 (ray x (time r p)) Source.base := by
  have s := West.side r 65 (target p u) v
  have q : Agree 64 (ray (input r p v u) (West.start r)) (build (compile u p) Source.base) := by
    intro j l
    rw [input,s.1 j l,target,if_neg (by omega)]
  obtain ⟨a,b⟩ := issue q
  rw [compile.length,←Carrier.add] at b
  refine ⟨?_,a,b⟩
  dsimp only
  rw [input,s.2,target,if_pos rfl,Bool.false_xor]

theorem execute (r : Formula α) (p : List Instruction) (i : Instruction)
    (s : List Instruction) (v : α → Bool) (u : Bool) :
    let x := input r (p++i::s) v u
    let n := time r p
    let c := eval u p (r.eval v)
    let b := i.update u c
    let d := i.write u b
    ray x n 65=c ∧ Fired (ray x (n+156)) b d ∧ Seen (ray x (n+168)) b d := by
  obtain ⟨e,a,_⟩ := enter_program r (p++i::s) v u
  have q := at_prefix (p:=p) (i:=i) (r:=s) a
  dsimp only at q
  rw [e,←Carrier.add,←Carrier.add,←Carrier.add,←Nat.add_assoc,←Nat.add_assoc] at q
  exact q

theorem terminal (r : Formula α) (p : List Instruction) (v : α → Bool) (u : Bool) :
    Holds (ray (input r p v u) (time r p)) 66 (control (eval u p (r.eval v))) := by
  obtain ⟨e,a,b⟩ := enter_program r p v u
  have q := live a
  rw [e,←Carrier.add] at q
  constructor
  · exact fun j l => (b j (by omega)).trans (by rw [Source.base,row,if_pos (by omega)])
  intro j l
  by_cases h : j=65
  · subst j
    change ray _ (West.start r+ticks p) 65=_
    rw [q]
    cases eval u p (r.eval v) <;> decide
  rw [b _ (by omega),Source.base,row,if_neg (by omega),if_pos (by omega),
    show (↑j:Int).toNat=j by omega]
  have g : ∀(c : Bool) (i : Fin 65), (control false).testBit i.val=(control c).testBit i.val := by
    decide +kernel
  exact g _ ⟨j,by omega⟩

end Script
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
