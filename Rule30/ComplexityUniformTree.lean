import Rule30.ComplexityUniformData
import Rule30.ComplexityRegular

/-!
Every root-to-leaf path has depth d. Each level uses exactly four
child visits. A finite control absorbs the change of polarity, so
there is no delimiter or additional instruction between subtrees.
-/
namespace Rule30.Complexity.Uniform
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type} {d : Nat}

inductive Tree (α : Type) : Nat → Type
  | leaf (p : Pin α) (flip : Bool) : Tree α 0
  | nand {d : Nat} (left right : Tree α d) : Tree α (d+1)

namespace Tree
variable (v : α → Bool)

def eval : {d : Nat} → Tree α d → Bool
  | _, .leaf p s => load v p ^^ s
  | _, .nand l r => !(eval l && eval r)

def direct (m : Mode) (flip : Bool) := if flip then (get m).dual else m

def place (m : Mode) (p : Pin α) (j : Nat) : Pin α :=
  match ((get m).bits >>> (2*j)) % 4 with
  | 0 => .z
  | 1 => .o
  | _ => p

def packet (m : Mode) (p : Pin α) : Plan α := (List.range 18).map (place m p)

theorem placed (m : Mode) (p : Pin α) (j : Nat) :
    load v (place m p j) = signal m (load v p) j := by
  unfold place signal
  generalize ((get m).bits >>> (2*j)) % 4 = k
  rcases k with (_|_|k) <;> rfl

theorem leaf_step (m : Mode) (p : Pin α) (s : Bool) (i : Cell) :
    execute v (packet (direct m s) p) i = act m (load v p ^^ s) i := by
  have h (q : Mode) : execute v (packet q p) i = act q (load v p) i := by
    rw [execute,packet,List.map_map,←terminal]
    have g : load v ∘ place q p=signal q (load v p) := by
      funext j
      exact placed v q p j
    rw [g,command]
  rw [h]
  cases s
  · rw [Bool.xor_false];rfl
  rw [Bool.xor_true]
  exact inverted m (load v p) i

def build : {d : Nat} → Tree α d → Mode → Plan α
  | _, .leaf p s, m => packet (direct m s) p
  | _, .nand l r, m =>
    let e := get m
    l.build e.left ++ r.build e.right ++ l.build e.again ++ r.build e.last

def size (d : Nat) := 18*4^d

theorem amount (t : Tree α d) (m : Mode) : (t.build m).length=size d := by
  induction t generalizing m with
  | leaf p s => simp [build,packet,size]
  | nand l r ih jh =>
    simp only [build,List.length_append,ih,jh,size,Nat.pow_succ]
    omega

theorem computes (t : Tree α d) (m : Mode) (i : Cell) :
    execute v (t.build m) i = act m (t.eval v) i := by
  induction t generalizing m i with
  | leaf p s => exact leaf_step v m p s i
  | nand l r ih jh =>
    simp only [build,join,ih,jh,eval]
    exact Uniform.nand m _ _ _

theorem result (t : Tree α d) :
    decide (execute v (t.build root) 2=2) = t.eval v := by
  rw [computes,top]

end Tree
end Rule30.Complexity.Uniform
