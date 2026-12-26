import Rule30.SuccinctBalanceCheckCells
import Rule30.SuccinctBalanceCheckExponent

/-! Linear bound in the actual binary encoding of the physical row, with no expansion of nested copies. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

theorem joinCode (u v : Word) :
    (Word.join u v).code.length=u.code.length+v.code.length+2 := by
  simp [Word.code,Nat.add_assoc]

theorem copiesCode (n : Nat) (v : Word) :
    (Word.copies n v).code.length=v.code.length+2*n.log2+5 := by
  rw [Word.code,List.length_cons,List.length_cons,List.length_append,number_length]
  omega

theorem wire (v : Word) (p q a b e : Bool) :
    (body v p q a b e).code.length≤62207*v.code.length+150000 := by
  have g := names (left p q a b e)
  have h := names right
  have i := names firstSix.reverse
  have j := names suffix.reverse
  have k := names (patch false).reverse
  have m := linear patch cost v
  have d := reserveBound v
  have g' : (left p q a b e).length=2053 := List.length_ofFn
  have h' : right.length=20 := List.length_ofFn
  have i' : firstSix.reverse.length=715*6 := by
    rw [List.length_reverse,firstSix,tapeSize,List.length_replicate]
  have j' : suffix.reverse.length=715*23 := by
    rw [List.length_reverse,suffix,tapeSize,List.length_replicate]
  rw [g'] at g
  rw [h'] at h
  rw [i'] at i
  rw [j'] at j
  rw [List.length_reverse,cost] at k
  simp only [body,slots,joinCode,copiesCode]
  omega

end Rule30.Succinct.Charge.Check.Compact
