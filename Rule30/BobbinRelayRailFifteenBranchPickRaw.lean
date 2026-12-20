import Rule30.BobbinRelayRailFifteenBranchPickStock

/-!
Two more ways of driving the selector. Cold and warm give XOR with
one raw input cell. A fixed hot trit instead uses a repeated two-cell
code. In each case the count and the full suffix survive.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def lamp (a : Bool) := if a then warm else cold
def single (b : Bool) := (if b then 0x69621 else 0x69620 : Nat).testBit
def pair (b : Bool) := (if b then 0x69620 else 0x69623 : Nat).testBit

def circuit (q : Carry) (p : Tape) (b : Bool) :=
  carry q p 19=cold ∧ ∀ j : Fin 19,send q p j.val=plate b j.val

theorem xorTable (a b : Bool) : circuit (lamp a) (single b) (a ^^ b) := by
  unfold circuit
  cases a <;> cases b <;> decide +kernel

theorem pairTable (b : Bool) : circuit hot (pair b) b := by
  unfold circuit
  cases b <;> decide +kernel

variable {x s p : Tape} {n i : Nat} {q : Carry} {a b : Bool}

theorem issue (h : At x n (q::line i)) (t : drop x n=prepare p s)
    (u : circuit q p b) :
    Has (passes x 1) (n+377) (i+(3+b.toNat)) ∧ drop (passes x 1) (n+377)=s := by
  obtain ⟨q0,z⟩ : state x n=q ∧ At (passes x 1) n (line i) := List.cons.inj h
  have w : Window x n 19 p := fun j l => (congrFun t j).trans (if_pos l)
  have r := w.send
  rw [q0] at r
  have e : state x (n+19)=cold := by
    rw [along,q0,sameCarry (x:=drop x n) (y:=p) (l:=19) w,u.1]
  exact store z (fun j l => (r j l).trans (u.2 ⟨j,l⟩)) (saved t e)

theorem act (h : At x n (q::line i)) (t : drop x n=prepare p (fillTrace three s))
    (u : circuit q p b) : Loaded (passes x 46) (n+377) (i+b.toNat) s := by
  obtain ⟨v,e⟩ := issue h t u
  rw [show 46=1+45 by decide,passes_add]
  exact useThree v e

theorem xorGate (h : At x n (lamp a::line i))
    (t : drop x n=prepare (single b) (fillTrace three s)) :
    Loaded (passes x 46) (n+377) (i+(a ^^ b).toNat) s :=
  act h t (xorTable a b)

theorem two (h : At x n (hot::line i)) (t : drop x n=prepare (pair b) (fillTrace three s)) :
    Loaded (passes x 46) (n+377) (i+b.toNat) s :=
  act h t (pairTable b)

theorem wireOne (t : drop x n=prepare (single b) s) (v : Bool) :
    drop (replace x n v) n=prepare (single v) s := by
  have e (b v : Bool) (j : Fin 19) :
      0<j.val → single b j.val=single v j.val := by decide +revert +kernel
  funext j
  rw [drop,replace,show x (n+j)=_ from congrFun t j]
  by_cases r : j=0
  · subst j;rw [if_pos (Nat.add_zero n)];cases v <;> rfl
  rw [if_neg (by omega),prepare,prepare,Rec.concat,Rec.concat]
  split
  · exact e b v ⟨j,by assumption⟩ (show 0<j by omega)
  rfl

theorem forced (h : At x n (lamp a::line i))
    (t : drop x n=prepare (single b) (fillTrace three s)) (v : Bool) :
    Loaded (passes (replace x n v) 46) (n+377) (i+(a ^^ v).toNat) s :=
  xorGate ((unchanged x n v _).trans h) (wireOne t v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
