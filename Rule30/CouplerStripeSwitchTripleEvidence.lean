import Rule30.CouplerStripeSwitchTripleBits
import Rule30.CouplerStripeSwitchTripleCheck

/-! Finite input contacts and the two return tests extracted from
the kernel calculation. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)

structure Contact (m : Input) (t : Nat) (b : Bool) : Prop where
  issue : (ray (field m) t 281,ray (field m) t 282)=code m
  value : ray (field m) t 283=b
  clear : ray (field m) t 284=false

structure Seen (m : Input) : Prop where
  a : ray (field m) 1 189=A m
  b : ray (field m) 1 233=B m
  c : ray (field m) 1 280=C m
  first : ray (field m) 24 233=((!A m) && B m)
  second : ray (field m) 30 280=((!B m) && (!C m))
  third : ray (field m) 45 280=(B m || C m)
  four : ray (field m) 117 279=(A m || B m)
  five : ray (field m) 117 280=(A m || ((!B m) && C m))
  one : Contact m 296 (prior m)
  two : Contact m 300 (!prior m)
  back : (frame m 308)%2^249=(frame m 294)%2^249
  diff : (frame m 301 ^^^ frame m 294)%2^(gap m+1)=2^gap m

theorem sight (m : Input) (t : Nat) (b : Bool) (h : test m (frame m t) b=true) :
    Contact m t b := by
  simp only [test,gate,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  rw [←actual,←actual,←actual,←actual] at h
  rcases h with ⟨⟨p,q⟩,r⟩
  exact ⟨p,q,r⟩

theorem seen (m : Input) : Seen m := by
  have h := trueCases m
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,j⟩,k⟩,l⟩,u⟩,v⟩
  rw [←actual] at a b c d e f g j
  exact ⟨a,b,c,d,e,f,g,j,sight m 296 _ k,sight m 300 _ l,u,v⟩

end Rule30.WriteChain.Switch.Triple
