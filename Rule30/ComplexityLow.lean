import Rule30.ComplexityPacked
import Rule30.ComplexityGames

/-!
Read the low address digits first. A table maps each state to one
state, independently at every position. Applying the thirteen maps
of a layer to the previous string and concatenating in order is exactly
lexicographic address enumeration. There is no Boolean quantification
in either the generator or the prediction task.
-/
namespace Rule30.Complexity.Packed
open Actions (Cell)
open Balanced
open Balanced.Op
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option Elab.async false

namespace Low
open Symbolic (Move play write)
variable {σ α : Type}
abbrev Layer (σ : Type) := List (σ → σ)

def generate (s : List σ) : List (Layer σ) → List σ
  | [] => s
  | g::gs => g.flatMap (fun f => (generate s gs).map f)

theorem width (s : List σ) (q : List (Layer σ)) (h : ∀g∈q,g.length=13) :
    (generate s q).length=13^q.length*s.length := by
  induction q with
  | nil => simp [generate]
  | cons g gs ih =>
    have l (v : List (σ → σ)) :
        (v.flatMap (fun f => (generate s gs).map f)).length=v.length*(generate s gs).length := by
      induction v with
      | nil => simp
      | cons f t j =>
        rw [List.flatMap_cons,List.length_append,List.length_map,j,
          List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [generate,l,h g (by simp),ih (fun t e=>h t (by simp [e])),List.length_cons,
        Nat.pow_succ,Nat.mul_comm _ 13,Nat.mul_assoc]

theorem six (k : Op) (i : Cell) : exec (List.replicate 6 k) i=i := by
  cases k <;> decide +revert +kernel

theorem repeatOrder (k : Op) (n : Nat) (i : Cell) :
    exec (List.replicate (6*n+1) k) i=act k i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show 6*(n+1)+1=6*n+1+6 by omega]
    have eq : List.replicate (6*n+1+6) k=
        List.replicate 6 k ++ List.replicate (6*n+1) k := by
      simp only [List.replicate_succ];rfl
    rw [eq,Balanced.append,six,ih]

def key : Move α → α
  | .existsBit k | .forAllBit k => k

def operation : Move α → Logic
  | .existsBit _ => .join
  | .forAllBit _ => .meet

def fixed (k : Op) : Slot α := (.fixed,k)

variable [DecidableEq α]

def set (j : α) (b : Bool) (s : Slot α) : Slot α :=
  match s.1 with
  | .fixed => s
  | .test i _ => if i=j then fixed (select (fun _=>b) s) else s

theorem substitute (a : α → Bool) (j : α) (b : Bool) (s : Slot α) :
    select a (set j b s)=select (write a j b) s := by
  rcases s with ⟨c,k⟩
  cases c with
  | fixed => rfl
  | test i x =>
    by_cases e : i=j <;> simp [set,select,fixed,enabled,write,e]

def port (j : α) : Port → Slot α → Slot α
  | .low => set j false
  | .high => set j true
  | .fixed k => fun _ => fixed k

def stage (q : Move α) : Layer (Slot α) := (operation q).code.map (port (key q))

theorem arity (q : Move α) : (stage q).length=13 := by
  rw [stage,List.length_map,thirteen]

def body (s : Script α) (qs : List (Move α)) : Script α :=
  generate s (qs.map stage)

theorem span (s : Script α) (qs : List (Move α)) :
    (body s qs).length=13^qs.length*s.length := by
  rw [body,width,List.length_map]
  intro g h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact arity q

theorem oneMod (s : Script α) (qs : List (Move α))
    (e : ∃ n,s.length=6*n+1) : ∃n,(body s qs).length=6*n+1 := by
  rw [span]
  induction qs with
  | nil => simpa using e
  | cons q qs ih =>
    obtain ⟨n,h⟩ := ih
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 13,Nat.mul_assoc,h]
    exact ⟨13*n+2,by omega⟩

omit [DecidableEq α] in
theorem control (a : α → Bool) (s : Script α) (k : Op)
    (e : ∃n,s.length=6*n+1) (i : Cell) :
    eval a (s.map (fun _=>fixed k)) i=act k i := by
  obtain ⟨n,h⟩ := e
  rw [eval,List.map_map,show s.map (select a ∘ fun _=>fixed k)=List.replicate s.length k from
       List.map_eq_replicate_iff.mpr (fun _ _ => rfl),h,repeatOrder]

theorem pass (a : α → Bool) (s : Script α) (j : α) (b : Bool) (i : Cell) :
    eval a (s.map (set j b)) i=eval (write a j b) s i := by
  rw [eval,eval,List.map_map,show select a ∘ set j b=select (write a j b) from
    funext (substitute a j b)]

end Low
end Rule30.Complexity.Packed
