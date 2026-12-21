import Rule30.ComplexityUniformTree

/-!
Random access to the positive projection. The four subblocks are equal
in length. Reading a base-four address digit follows one of them and
selects the new control state. No sibling is queried in this recursion.
-/
namespace Rule30.Complexity.Uniform
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type} {d : Nat}
namespace Tree

def atCommand : {d : Nat} → Tree α d → Mode → Nat → Pin α
  | _, .leaf p s, m, k => place (direct m s) p k
  | n+1, .nand l r, m, k =>
    let e := get m
    if k<size n then l.atCommand e.left k
    else if k<2*size n then r.atCommand e.right (k-size n)
    else if k<3*size n then l.atCommand e.again (k-2*size n)
    else r.atCommand e.last (k-3*size n)

theorem address (t : Tree α d) (m : Mode) (i : Nat) (h : i<(t.build m).length) :
    t.atCommand m i=(t.build m)[i] := by
  induction t generalizing m i with
  | leaf p s =>
    simp only [build,atCommand,packet,List.getElem_map,List.getElem_range]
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

def wire (t : Tree α d) (j : Nat) :=
  grid (size d) (t.atCommand root) j

theorem physical (t : Tree α d) (v : α → Bool) :
    Balanced.predict (clock (size d)) (fun j=>load v (t.wire j.val))=t.eval v := by
  have e := regular v (t.build root) (t.atCommand root) (t.address root)
  rw [amount,t.result v] at e
  exact e

theorem ticks (d : Nat) : clock (size d)=12+122040*4^d := by
  unfold clock size
  omega

end Tree
end Rule30.Complexity.Uniform
