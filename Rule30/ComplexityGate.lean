import Rule30.ComplexityUniform

/-! The mode table can complement an entire subtree. A NOT costs
nothing in the physical program. AND and OR each take one level of
four equally sized child visits, as does NAND. -/
namespace Rule30.Complexity.Uniform
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type} {d : Nat}

inductive Gate (α : Type) : Nat → Type
  | leaf (p : Pin α) (flip : Bool) : Gate α 0
  | flip {d : Nat} (child : Gate α d) : Gate α d
  | nand {d : Nat} (left right : Gate α d) : Gate α (d+1)

namespace Gate
open Tree (size packet direct place leaf_step)
variable (v : α → Bool)

def eval : {d : Nat} → Gate α d → Bool
  | _, .leaf p s => load v p ^^ s
  | _, .nand l r => !(eval l && eval r)
  | _, .flip t => !(eval t)

def branch (ex : Bool) (a b : Gate α d) : Gate α (d+1) :=
  if ex then .nand (.flip a) (.flip b)
  else .flip (.nand a b)

theorem combine (ex : Bool) (a b : Gate α d) :
    eval v (branch ex a b) =
    (if ex then (eval v a || eval v b) else (eval v a && eval v b)) := by
  cases ex <;> simp only [branch,Bool.false_eq_true,↓reduceIte,eval] <;>
    cases eval v a <;> cases eval v b <;> rfl

def build : {d : Nat} → Gate α d → Mode → Plan α
  | _, .leaf p s, m => packet (direct m s) p
  | _, .flip t, m => t.build (get m).dual
  | _, .nand l r, m =>
    let e := get m
    l.build e.left ++ r.build e.right ++ l.build e.again ++ r.build e.last

theorem amount (t : Gate α d) (m : Mode) : (t.build m).length=size d := by
  induction t generalizing m with
  | leaf p s => simp [build,packet,size]
  | flip t ih => rw [build,ih]
  | nand l r ih jh =>
    simp only [build,List.length_append,ih,jh,size,Nat.pow_succ]
    omega

theorem computes (t : Gate α d) (m : Mode) (i : Cell) :
    execute v (t.build m) i = act m (t.eval v) i := by
  induction t generalizing m i with
  | leaf p s => exact leaf_step v m p s i
  | flip t ih => rw [build,ih,eval,inverted]
  | nand l r ih jh =>
    simp only [build,join,ih,jh,eval]
    exact Uniform.nand m _ _ _

theorem result (t : Gate α d) :
    decide (execute v (t.build root) 2=2) = t.eval v := by
  rw [computes,top]

def atCommand : {d : Nat} → Gate α d → Mode → Nat → Pin α
  | _, .leaf p s, m, k => place (direct m s) p k
  | _, .flip t, m, k => t.atCommand (get m).dual k
  | n+1, .nand l r, m, k =>
    let e := get m
    if k<size n then l.atCommand e.left k
    else if k<2*size n then r.atCommand e.right (k-size n)
    else if k<3*size n then l.atCommand e.again (k-2*size n)
    else r.atCommand e.last (k-3*size n)

theorem address (t : Gate α d) (m : Mode) (i : Nat) (h : i<(t.build m).length) :
    t.atCommand m i=(t.build m)[i] := by
  induction t generalizing m i with
  | leaf p s =>
    simp only [build,atCommand,packet,List.getElem_map,List.getElem_range]
  | flip t ih =>
    simp only [atCommand,build]
    exact ih _ i h
  | @nand n l r ih jh =>
    rw [amount,size,Nat.pow_succ] at h
    simp only [build,atCommand]
    have a := l.amount (get m).left
    have b := r.amount (get m).right
    have c := l.amount (get m).again
    have e := r.amount (get m).last
    have y : i<4*size n := by unfold size;omega
    split
    · rw [List.getElem_append_left (by simp only [List.length_append];omega),
        List.getElem_append_left (by simp only [List.length_append];omega),
        List.getElem_append_left (by omega)]
      exact ih _ _ _
    split
    · rw [List.getElem_append_left (by simp only [List.length_append];omega),
        List.getElem_append_left (by simp only [List.length_append];omega),
        List.getElem_append_right (by omega)]
      rw [jh _ _ (by omega)]
      congr 1
      omega
    split
    · rw [List.getElem_append_left (by simp only [List.length_append];omega),
        List.getElem_append_right (by simp only [List.length_append];omega)]
      rw [ih _ _ (by omega)]
      congr 1
      simp only [List.length_append]
      omega
    rw [List.getElem_append_right (by simp only [List.length_append];omega)]
    rw [jh _ _ (by omega)]
    congr 1
    simp only [List.length_append]
    omega

def wire (t : Gate α d) (j : Nat) :=
  grid (size d) (t.atCommand root) j

theorem physical (t : Gate α d) (v : α → Bool) :
    Balanced.predict (clock (size d)) (fun j=>load v (t.wire j.val))=t.eval v := by
  have e := regular v (t.build root) (t.atCommand root) (t.address root)
  rw [amount,t.result v] at e
  exact e

end Gate
end Rule30.Complexity.Uniform
