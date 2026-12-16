import Rule30.CyclicScanHornWriting

/-! The two actual appends D(b) and H(a) cross all older input blocks and arrive back in order. Every intermediate 0010 appends a real four-zero word and 0000 contributes nothing. -/
namespace Rule30.CyclicScan.Horn
open CTS
open Symbol
set_option Elab.async false

variable {p q i : Nat} {a b : Bool}

theorem combine (i j : Nat) (x : Symbol) :
    List.replicate (i+j) x=List.replicate i x ++ List.replicate j x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem consumed (h : i≤p) (q : Nat) (a b : Bool) :
    line p q a b (2+i)=List.replicate (p-i) hold ++
      (List.replicate (q+1) (D b) ++ H a::List.replicate i zero) := by
  have v := moveD true i
  rw [show D true=hold by rfl] at v
  rw [line,add,←line,two]
  rw [show List.replicate p hold=List.replicate i hold ++ List.replicate (p-i) hold by
    rw [←combine,Nat.add_sub_of_le h]]
  rw [List.append_assoc,v]
  simp [blanks,List.append_assoc]

theorem residual (p : Nat) (h : i≤q+1) (a b : Bool) :
    line p q a b (2+p+i)=List.replicate (q+1-i) (D b) ++
      H a::(List.replicate p zero ++ blanks b i) := by
  rw [line,add,←line,consumed (Nat.le_refl _),Nat.sub_self,List.replicate_zero,List.nil_append]
  rw [show List.replicate (q+1) (D b)=List.replicate i (D b) ++
      List.replicate (q+1-i) (D b) by rw [←combine,Nat.add_sub_of_le h]]
  rw [List.append_assoc,moveD]
  simp [List.append_assoc]

theorem fifo (p q : Nat) (a b : Bool) :
    line p q a b (first p q)=D b::H a::(List.replicate p zero ++ blanks b q) ∧
    line p q a b (second p q)=H a::(List.replicate p zero ++ blanks b (q+1)) := by
  constructor
  · rw [first,residual p (show q≤q+1 by omega),show q+1-q=1 by omega]
    rfl
  rw [second,first,Nat.add_assoc,residual p (Nat.le_refl _),Nat.sub_self]
  rfl

theorem released (p q : Nat) (a b : Bool) :
    line p q a b (second p q+1)=List.replicate p zero ++ (blanks b (q+1) ++ keep a) := by
  change pop (line p q a b (second p q))=_
  rw [(fifo p q a b).2,pop,(generated a b).2.2.2,List.append_assoc]

end Rule30.CyclicScan.Horn
