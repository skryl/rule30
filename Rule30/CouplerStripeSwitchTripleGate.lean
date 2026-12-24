import Rule30.CouplerStripeSwitchTripleReturn

/-! Two contacts with the same selected command and opposite old
targets. The gate acts on both values repeatedly on the same orbit. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def instruction (m : Input) (q : Bool) :=
  if A m then q else if B m then true else if C m then !q else false

def evaluate (p : Bool × Bool) (q : Bool) := localRule p.1 p.2 q

theorem decode (m : Input) (q : Bool) : evaluate (code m) q=instruction m q := by
  unfold evaluate code instruction
  cases A m <;> cases B m <;> cases C m <;> cases q <;> decide

theorem all (p : Bool × Bool) : ∃m : Input,code m=p := by
  obtain ⟨x,y⟩ := p
  cases x <;> cases y
  · exact ⟨⟨true,false,false,false,false,false⟩,by decide⟩
  · exact ⟨⟨false,false,true,false,false,false⟩,by decide⟩
  · exact ⟨⟨false,false,false,false,true,false⟩,by decide⟩
  exact ⟨⟨false,false,false,false,false,false⟩,by decide⟩

variable {m : Input} {t : Nat} {b : Bool}

theorem Contact.write (a : Contact m t b) :
    ray (field m) (t+1) 283=instruction m b ∧
    ray (field m) (t+1) 284=((code m).2 ^^ b) := by
  have e := congrArg Prod.snd a.issue
  change ray (field m) t 282=(code m).2 at e
  constructor
  · rw [Carrier.advance,show (283:Int)-2=281 by decide,show (283:Int)-1=282 by decide,
        a.value,←decode,←a.issue]
    rfl
  rw [Carrier.advance,show (284:Int)-2=282 by decide,show (284:Int)-1=283 by decide,
    a.clear,a.value,e,localRule,Bool.or_false]

theorem both (m : Input) (n : Nat) (q : Bool) :
    ∃t,(t=296+14*n ∨ t=300+14*n) ∧ Contact m t q ∧
      ray (field m) (t+1) 283=instruction m q := by
  obtain ⟨a,b⟩ := contacts m n
  by_cases e : q=prior m
  · subst q
    exact ⟨_,Or.inl rfl,a,a.write.1⟩
  have v := (show ∀x y : Bool,x≠y → x=(!y) by decide) _ _ e
  rw [v]
  exact ⟨_,Or.inr rfl,b,b.write.1⟩

theorem truth (m : Input) :
    instruction m (prior m)=((!A m) && B m) ∧
    ((code m).2 ^^ prior m)=(!(A m || B m)) ∧
    instruction m (!prior m)=(A m || B m || C m) ∧
    ((code m).2 ^^ (!prior m))=(A m || B m) := by
  unfold instruction prior code
  cases A m <;> cases B m <;> cases C m <;> decide

theorem outputs (m : Input) (n : Nat) :
    ray (field m) (296+14*n+1) 283=((!A m) && B m) ∧
    ray (field m) (296+14*n+1) 284=(!(A m || B m)) ∧
    ray (field m) (300+14*n+1) 283=(A m || B m || C m) ∧
    ray (field m) (300+14*n+1) 284=(A m || B m) := by
  obtain ⟨a,b⟩ := contacts m n
  rw [a.write.1,a.write.2,b.write.1,b.write.2]
  exact truth m

end Rule30.WriteChain.Switch.Triple
