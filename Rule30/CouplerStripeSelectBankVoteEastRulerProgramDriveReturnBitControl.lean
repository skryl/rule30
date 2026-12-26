import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBitEdit

/-! One pin controls an arbitrarily distant subsequent
write, with no variation anywhere else in the initial row.
Where the address is used, the checked data are the raw sum
or branch output at the earlier gate. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] cell tile header word

def retain (es : List Entry) : List Order := es.map (fun e => ⟨e,.hold⟩)

theorem carry (es : List Entry) (b : Bool) : (retain es).foldl forward b=b := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (retain es).foldl forward b=b
    exact ih

def raw (x : Row) (n m : Nat) (g : Op) :=
  match g with
  | .orGate | .orNot => cell x (whenAt n 0 m+1) (site n 0-2)
  | .xorGate | .xorNot => cell x (whenAt n 0 m+1) (site n 0-1)

def setupRow (y : Row) (op c : Bool) (us : List Inst) (u : Inst)
    (es : List Entry) (r : Order) (rs : List Order) :=
  row y op c (us++[u]) (retain es ++ r::rs)

variable (y : Row) (op c : Bool) (us : List Inst) (u : Inst)
    (es : List Entry) (r : Order) (rs : List Order) (m : Nat)

theorem coupled :
    let x := setupRow y op c us u es r rs
    let a := address op c us []
    let b := raw x us.length m u.op
    Visit x (whenAt us.length 0 m) (site us.length 0) a (spec u) ∧
    b=apply a u ∧
    whenAt us.length 0 m+1<whenAt (us.length+1) es.length m ∧
    Visit x (whenAt (us.length+1) es.length m) (site (us.length+1) es.length) b r := by
  let x := setupRow y op c us u es r rs
  have h : Installed x op c (tape (us++[u]) (retain es ++ r::rs)) := setup _ _ _ _
  have w : raw x us.length m u.op=apply (address op c us []) u := by
    have z := produced (u:=u) (vs:=[]) (us:=us) h m
    rcases u with ⟨g,d⟩
    cases g <;> exact z
  refine ⟨issue (us:=us) (vs:=[]) h m,w,later ..,?_⟩
  have z := write (rs:=retain es) (ss:=rs) h m
  rw [address,carry,List.foldl_append,List.foldl_cons,List.foldl_nil] at z
  have l : (retain es).length=es.length := by simp [retain]
  rw [l,List.length_append,List.length_singleton] at z
  rw [w]
  exact z

def signal (y : Row) (op c : Bool) (us : List Inst) (es : List Entry) (r : Order)
    (rs : List Order) (m : Nat) (b : Bool) :=
  let x := setupRow y op c us ⟨.xorGate,b⟩ es r rs
  cell x (whenAt (us.length+1) es.length m) (site (us.length+1) es.length)

theorem control (tag : r.entry.tag=.low ∨ r.entry.tag=.high) :
    signal y op c us es r rs m true=(!signal y op c us es r rs m false) := by
  have p := coupled y op c us ⟨.xorGate,true⟩ es r rs m
  have q := coupled y op c us ⟨.xorGate,false⟩ es r rs m
  dsimp only [signal]
  rw [p.2.2.2.data,q.2.2.2.data,p.2.1,q.2.1,updateBit,updateBit]
  rcases tag with t|t <;> rw [t] <;>
    cases r.entry.d <;> cases address op c us [] <;> rfl

theorem protect (tag : r.entry.tag=.keep) (g : Op) (b : Bool) :
    let x := setupRow y op c us ⟨g,b⟩ es r rs
    cell x (whenAt (us.length+1) es.length m) (site (us.length+1) es.length)=r.entry.d := by
  have p := coupled y op c us ⟨g,b⟩ es r rs m
  dsimp only
  rw [p.2.2.2.data,updateBit,tag,mask,Bool.xor_false]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
