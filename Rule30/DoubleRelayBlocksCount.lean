import Rule30.DoubleRelayBlocks

/-!
Counting is used in the verification only. In the X direction the
first active block leaves its first group unused. The controller
keeps one pending unit, so every active group before the fixed
last slot has a strictly positive second X test.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Fixed (Bits)

theorem appendRun (i j : Nat) (k : Part) :
    List.replicate i k++List.replicate j k=List.replicate (i+j) k := by
  induction i with
  | zero => simp
  | succ i ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem useRoles (k : Part) (j : Nat) :
    roles (List.replicate j (.use k))=List.replicate j k := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (List.cons k) ih

theorem idleRoles (j : Nat) :
    roles (List.replicate j .idleX)=[] ∧ roles (List.replicate j .idleY)=[] := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => exact ih

theorem earnRoles (b : Bool) (j : Nat) :
    roles (earn b j)=List.replicate (if b then j else 0) work := by
  cases b
  · exact (idleRoles j).2
  exact useRoles _ _

theorem payRoles (b s : Bool) (j : Nat) :
    roles (pay b s j)=List.replicate (if b then j-(if s then 0 else 1) else 0) give := by
  cases b
  · exact (idleRoles j).1
  cases s
  · exact useRoles _ _
  exact useRoles _ _

theorem radix (b : Bool) (bs : Bits) (j : Nat) :
    value (b::bs)*j=(if b then j else 0)+value bs*(2*j) := by
  rw [value,Nat.add_mul,Nat.mul_comm 2 (value bs),Nat.mul_assoc]
  cases b <;> simp

theorem positive (bs : Bits) : any bs=decide (0<value bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [any] at ih
    cases b <;> simp [any,value,ih] <;> omega

theorem ysRoles (bs : Bits) (j : Nat) :
    roles (ys bs j)=List.replicate (value bs*j) work := by
  induction bs generalizing j with
  | nil => simp [ys,value,roles]
  | cons b bs ih =>
    change roles (earn b j++ys bs (2*j))=_
    rw [rolesJoin,earnRoles,ih,appendRun,radix]

theorem xsRoles (bs : Bits) (j : Nat) (s : Bool) (p : 0<j) :
    roles (xs bs j s)=List.replicate (value bs*j-(if s then 0 else 1)) give := by
  induction bs generalizing j s with
  | nil => simp [xs,value,roles]
  | cons b bs ih =>
    change roles (pay b s j++xs bs (2*j) (s || b))=_
    rw [rolesJoin,payRoles,ih _ _ (by omega),appendRun,radix]
    congr 1
    cases b <;> cases s <;> simp <;> omega

theorem disabled {bs : Bits} (h : any bs=false) :
    roles (plan bs false)=[Part.finish] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have f : b=false ∧ any bs=false := by simpa [any] using h
    obtain ⟨rfl,v⟩ := f
    have z : value bs=0 := by rw [positive] at v;simp at v;exact v
    rw [plan,records,route]
    change roles (_++_++_++_++plan bs (any bs))=_
    rw [rolesJoin,rolesJoin,rolesJoin,rolesJoin,ysRoles,xsRoles _ _ _ (by decide),v,ih v,z]
    rfl

theorem raised (b : Bool) (bs : Bits) :
    roles (plan (b::bs) true)=List.replicate (value bs) work++
      center b::(List.replicate (value bs-1) give++
        if any bs then last::roles (plan bs true) else [Part.finish]) := by
  rw [plan,records,route]
  change roles (_++_++_++_++plan bs (any bs))=_
  rw [rolesJoin,rolesJoin,rolesJoin,rolesJoin,ysRoles,xsRoles _ _ _ (by decide),Nat.mul_one]
  cases v : any bs with
  | false => rw [disabled v];simp [roles,middle,close,Token.role]
  | true => simp [roles,middle,close,Token.role]

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
