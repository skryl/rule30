import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBitBank

/-! The independent physical edit law. It acts on an
arbitrary instruction and keeps every other initial site,
including the full later bank, fixed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] cell tile header

def pinAt (n : Nat) := site n 0-1

private theorem apart (p q : List Bool) (b d : Bool) (n : Nat) (l : n≠p.length) :
    (p++b::q)[n]?=(p++d::q)[n]? := by
  by_cases e : n<p.length
  · rw [List.getElem?_append_left e,List.getElem?_append_left e]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    show n-p.length=n-p.length-1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ]

theorem shape (us vs : List Inst) (g : Op) (b : Bool) (rs : List Order) :
    tape (us++⟨g,b⟩::vs) rs=(tape us [] ++ head g) ++
      b::(tail g ++ (pieces vs ++ program rs)) := by
  simp only [stream,word,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem input (y : Row) (op c : Bool) (us vs : List Inst) (g : Op) (b : Bool)
    (rs : List Order) :
    row y op c (us++⟨g,b⟩::vs) rs (pinAt us.length)=b := by
  have z : pinAt us.length<0 := by unfold pinAt site;omega
  rw [row,shape,init,if_neg (by omega)]
  have l : (-1-pinAt us.length).toNat=(tape us [] ++ head g).length := by
    rw [List.length_append,size,headLength,List.length_nil]
    unfold pinAt site
    omega
  rw [l,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem single (y : Row) (op c : Bool) (us vs : List Inst) (g : Op) (b d : Bool)
    (rs : List Order) (i : Int) (l : i≠pinAt us.length) :
    row y op c (us++⟨g,b⟩::vs) rs i=row y op c (us++⟨g,d⟩::vs) rs i := by
  rw [row,row,shape,shape,init,init]
  by_cases v : 0≤i
  · rw [if_pos v,if_pos v]
  have k : (-1-i).toNat≠(tape us [] ++ head g).length := by
    rw [List.length_append,size,headLength,List.length_nil]
    unfold pinAt site at l
    omega
  rw [if_neg v,if_neg v,apart _ _ b d _ k]

theorem compact (y : Row) (op c : Bool) (us : List Inst) (rs : List Order) :
    let x := row y op c us rs
    (∀j : Int,j< -10-48*↑us.length-66*↑rs.length → x j=y j) ∧
    (∀j : Int,16<j → x j=false) := by
  obtain ⟨a,b⟩ := outside y op c (tape us rs)
  exact ⟨fun _ l => a _ (by rw [size];omega),b⟩

theorem later (n k m : Nat) : whenAt n 0 m+1<whenAt (n+1) k m := by
  let a := 29+48*n+66*0
  let b := 48+66*k
  have h := large a m
  have z : date (29+48*(n+1)+66*k) m=date a m * 2^b := by
    rw [show 29+48*(n+1)+66*k=a+b by unfold a b;omega,date,date,Nat.pow_add,
      ←Nat.mul_assoc,Nat.mul_right_comm]
  have v := Nat.pow_le_pow_right (by decide : 2>0) (show 1≤b by unfold b;omega)
  have g := Nat.mul_le_mul_left (date a m) v
  rw [whenAt,whenAt,z]
  unfold a at *
  omega

theorem produced {x : Row} {op c : Bool} {us vs : List Inst} {u : Inst}
    {rs : List Order} (h : Installed x op c (tape (us++u::vs) rs)) (m : Nat) :
    emit x (whenAt us.length 0 m) (site us.length 0) (spec u).route (address op c us [])=
      apply (address op c us []) u :=
  (issue h m).output.trans (function _ _)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
