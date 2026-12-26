import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBit

/-! The one-pin operator prefix can feed any list of full
addressed orders. Every opcode remains unchanged when its
operand is flipped. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] cell tile header word

theorem seen {x : Row} {t : Nat} {o : Int} {a : Bool} {u : Inst} (h : Fits x 0 o (word u)) (v : Fits x t o ((word u).take 19))
    (p : history x o t 6=port a) (l : 6≤t) :
    Visit x (t-6) (o-17) a (spec u) := by
  obtain ⟨m,n,q⟩ := literal u
  obtain ⟨g,d,z,vv⟩ := read u a
  have portAt (i : Nat) (k : i<19) :
      cell x (t-6) (o-1-↑i)=sample (scan (port a) ((word u).take (i+1))) 5 := by
    rw [tap v l i 5 (by simpa) (by decide),p,List.take_take,Nat.min_eq_left (by omega)]
  have A : cell x (t-6) (o-17+1)=false := by
    rw [show o-17+1=o-1-↑(15:Nat) by omega,portAt _ (by decide)]
    exact g
  have B : cell x (t-6) (o-17)=updateBit (spec u).entry a := by
    rw [show o-17=o-1-↑(16:Nat) by omega,portAt _ (by decide)]
    exact d
  have C : cell x (t-6) (o-17-1)=(spec u).entry.z := by
    rw [show o-17-1=o-1-↑(17:Nat) by omega,portAt _ (by decide)]
    exact z
  have D : cell x (t-6) (o-17-2)=(spec u).entry.u := by
    rw [show o-17-2=o-1-↑(18:Nat) by omega,portAt _ (by decide)]
    exact vv
  have E := (low A).handed
  rw [C,B] at E
  have F : cell x (t-6+1) (o-17-2)=((spec u).entry.u ^^ ((spec u).entry.z || updateBit (spec u).entry a)) := by
    rw [update,show o-17-2+1=o-17-1 by omega,Int.sub_add_cancel,D,C,B]
  refine ⟨?_,A,B,C,D,low A,E,F,?_⟩
  · rw [show o-17-2=o-1-↑(18:Nat) by omega,show o-17-1=o-1-↑(17:Nat) by omega,
      show o-17=o-1-↑(16:Nat) by omega]
    exact ⟨(h _ _).trans m,(h _ _).trans n,(h _ _).trans q⟩
  rw [emit,B,E,F]
  rfl

def pieces : List Inst → List Bool
  | [] => []
  | u::us => word u ++ pieces us

def tape (us : List Inst) (rs : List Order) := header ++ pieces us ++ program rs
def address (op c : Bool) (us : List Inst) (rs : List Order) :=
  rs.foldl forward (us.foldl apply (selector op c))

def site (n k : Nat) : Int := -27-48*↑n-66*↑k
def whenAt (n k m : Nat) := date (29+48*n+66*k) m-6

def row (y : Row) (op c : Bool) (us : List Inst) (rs : List Order) :=
  init y op c (tape us rs)

@[simp] theorem piecesLength (us : List Inst) : (pieces us).length=48*us.length := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [pieces,ih,Nat.mul_succ,Nat.add_comm]

@[simp] theorem size (us : List Inst) (rs : List Order) :
    (tape us rs).length=10+48*us.length+66*rs.length := by simp [tape,Nat.add_assoc]

theorem join (us vs : List Inst) : pieces (us++vs)=pieces us ++ pieces vs := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [pieces,ih,List.append_assoc]

theorem scanBits (us : List Inst) (a : Bool) :
    scan (port a) (pieces us)=port (us.foldl apply a) := by
  induction us generalizing a with
  | nil => rfl
  | cons u us ih => rw [pieces,append,next,ih,List.foldl_cons]

theorem stream (us vs : List Inst) (u : Inst) (rs : List Order) :
    tape (us++u::vs) rs=tape us [] ++ (word u ++ (pieces vs ++ program rs)) := by
  simp only [tape,join,pieces,program,List.append_nil,List.append_assoc]

theorem finish (us : List Inst) (rs ss : List Order) (r : Order) :
    tape us (rs++r::ss)=tape us rs ++ (tile r.entry ++ (link r ++ program ss)) := by
  simp only [tape,Return.join,program,record,List.append_assoc]

variable {x : Row} {op c : Bool} {rs ss : List Order} {r : Order}
  {us vs : List Inst} {u : Inst} {t : Nat} {v w : List Bool}

theorem align (h : Installed x op c (tape us rs ++ (v ++ w))) (l : 19≤v.length)
    (m : Nat) :
    let n := 29+48*us.length+66*rs.length
    let b : Int := 0-↑(tape us rs).length
    Fits x (date n m) b (v.take 19) ∧
    history x b (date n m) 6=port (address op c us rs) := by
  have p : Installed x op c (tape us rs ++ v.take 19) := by
    have q := h.payload
    rw [←List.take_append_drop 19 v,List.append_assoc,←List.append_assoc] at q
    exact ⟨h.controller,q.head⟩
  have b := matched p m
  have k : 6≤date (tape us rs ++ v.take 19).length m :=
    Nat.le_trans (by decide) (large _ _)
  have a := path b.head k
  rw [incoming p m 6 k,tape,append,append,release,scanBits,steps] at a
  have y : (tape us rs ++ v.take 19).length=29+48*us.length+66*rs.length := by
    rw [List.length_append,size,List.length_take,Nat.min_eq_left l]
    omega
  dsimp only
  rw [←y]
  exact ⟨b.rest,a⟩

theorem issue (h : Installed x op c (tape (us++u::vs) rs)) (m : Nat) :
    Visit x (whenAt us.length 0 m) (site us.length 0) (address op c us []) (spec u) := by
  rw [stream] at h
  obtain ⟨v,p⟩ := align h (by simp) m
  have q := seen h.payload.rest.head v p (Nat.le_trans (by decide) (large _ _))
  rw [show 0-↑(tape us []).length-17=site us.length 0 by rw [size,site];simp;omega] at q
  exact q

theorem write (h : Installed x op c (tape us (rs++r::ss))) (m : Nat) :
    Visit x (whenAt us.length rs.length m) (site us.length rs.length)
      (address op c us rs) r := by
  rw [finish] at h
  obtain ⟨v,p⟩ := align h (by simp) m
  have q := Return.seen (r:=r) h.payload.rest.head v p
    (Nat.le_trans (by decide) (large _ _))
  rw [show 0-↑(tape us rs).length-17=site us.length rs.length by rw [size,site];omega] at q
  exact q

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Bit
