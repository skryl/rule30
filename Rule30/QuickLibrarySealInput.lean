import Rule30.QuickLibrarySealUse

/-!
Compile the first three operands backwards. The two programs differ
only in their higher rays. In particular the very same low cells give
the same load, write, XOR and test, before the first return. In the
empty program the entire designated payload is then restored.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

def undo (e f : Bool) (x : Bits) : Bits :=
  let a := x.1 ^^ (e || f)
  let b := x.2.1 ^^ (a || e)
  (a,b,x.2.2 ^^ (a || b))

theorem cancel (e f : Bool) (x : Bits) : one e f (undo e f x)=x := by
  rcases x with ⟨a,b,c⟩
  decide +revert

def prepare (x : Row) (r : Int) : Nat → Bits → Bits
  | 0, d => d
  | k+1, d => prepare x r k (undo (moving x k (r+1)) (moving x k (r+2)) d)

def put (x : Row) (r : Int) (d : Bits) (tail : Row) : Row := fun i =>
  if r<i then x i else if r=i then d.1 else if r-1=i then d.2.1
    else if r-2=i then d.2.2 else tail i

theorem putRead (x : Row) (r : Int) (d : Bits) (tail : Row) : read (put x r d tail) r=d := by
  simp only [read,put,Int.lt_irrefl,if_false,if_true]
  simp [show ¬r<r-1 by omega,show ¬r<r-2 by omega,show ¬r=r-1 by omega,show ¬r=r-2 by omega,
    show ¬r-1=r-2 by omega]

theorem putUpper (x : Row) (r : Int) (d : Bits) (tail : Row) : Upper r (put x r d tail) x :=
  fun _ h => if_pos h

variable {x y z : Row} {l h r : Int} {n t : Nat} {s : Keys}

theorem prepared (a : Upper r y x) (k : Nat) (d : Bits)
    (b : read y r=prepare x r k d) : read (moving y k) r=d := by
  induction k generalizing d with
  | zero => rw [moving_zero]; exact b
  | succ k ih =>
    rw [prepare] at b
    rw [one_step,above a _ _ (by omega),above a _ _ (by omega),ih _ b,cancel]

def encode (x : Row) (r : Int) (t : Nat) (s : Keys) (d : Bits) (tail : Row) (on : Bool) :=
  put (if on then x else plate) r (prepare x r (t+(times s).load) d) tail

theorem higher (x : Row) (r : Int) (t : Nat) (s : Keys) (d : Bits) (tail : Row) (on : Bool) :
    Upper r (encode x r t s d tail on) (if on then x else plate) := putUpper _ _ _ _

theorem lower (x : Row) (r : Int) (t : Nat) (s : Keys) (d : Bits) (tail : Row) (on : Bool)
    (i : Int) (lt : i<r-2) : encode x r t s d tail on i=tail i := by
  rw [encode,put,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem Station.runs (g : Station x r n t s) (d : Bits) (tail : Row) (on : Bool) :
    Acts (encode x r t s d tail on) r n t s on := by
  cases on
  · exact g.idle (putUpper _ _ _ _)
  exact g.active (putUpper _ _ _ _)

theorem Station.first (_g : Station x r n t s) (d : Bits) (tail : Row) :
    load (encode x r t s d tail true) r n t s 0=d := by
  have a : Upper r (encode x r t s d tail true) x := higher _ _ _ _ _ _ _
  rw [load,atTick,start,Nat.zero_mul,Nat.zero_add]
  exact prepared a _ _ (putRead _ _ _ _)

theorem Patch.common (g : Patch x l h) (t : Nat) (s : Keys)
    (d : Bits) (tail : Row) (i : Int) (lt : i<l) :
    encode x r t s d tail false i=encode x r t s d tail true i := by
  simp [encode,put,g.low i lt]

theorem Station.issued (g : Station x r n t s) (p : Patch x l h) (far : r+810<l)
    (d : Bits) (tail : Row) (on : Bool) : load (encode x r t s d tail on) r n t s 0=d := by
  cases on
  · have k : t+(times s).load≤402 := by have := order s; have := g.early; omega
    have eq (i : Int) (le : i≤r) :
        moving (encode x r t s d tail false) (t+(times s).load) i=
          moving (encode x r t s d tail true) (t+(times s).load) i := by
      apply light_cone
      intro j _ hi
      exact p.common _ _ _ _ _ (by omega)
    refine Eq.trans ?_ (g.first d tail)
    simp only [load,atTick,start,Nat.zero_mul,Nat.zero_add,read]
    rw [eq r (by omega),eq (r-1) (by omega),eq (r-2) (by omega)]
  exact g.first d tail

/-- Addresses and both records can be prescribed. The disabled program
has the same first write, and makes exactly the opposite retention choice. -/
theorem Station.commit (g : Station x r n t s) (p : Patch x l h) (far : r+810<l)
    (d : Bits) (tail : Row) (on : Bool) :
    let y := encode x r t s d tail on
    load y r n t s 0=d ∧ written y r n t s 0=flip d ∧
    mixed y r n t s 0=mix (flip d) ∧ tested y r n t s 0=branch (flip d) ∧
    choose d.1 (load y r n t s 1)=(choose d.1 d ^^ on) := by
  have b := g.runs d tail on
  have a := g.issued p far d tail on
  dsimp only
  rw [b.use,b.select,b.store,a]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have c : address (encode x r t s d tail on) r n t s 0=d.1 := congrArg Prod.fst a
  have u := (b.write 0).2.1
  rw [c,a] at u
  cases on
  · have e := (b.discard 0).2
    rw [c,u] at e
    simpa using e
  have e := (b.reuse 0).2.1
  rw [c,u] at e
  simpa using e

/-- Every cell of the indicated payload, at every phase, returns in the
disabled program. The unobserved data farther below it are arbitrary. -/
theorem restored (x : Row) (r : Int) (n t : Nat) (s : Keys) (d : Bits) (tail : Row)
    (i : Int) (gt : r-↑n<i) (m k : Nat) :
    let y := encode x r t s d tail false
    moving y (m*periodAt n+k) i=moving y k i := by
  have h : Upper r (encode x r t s d tail false) plate := higher _ _ _ _ _ _ _
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m+1)*periodAt n+k=periodAt n+(m*periodAt n+k) by rw [Nat.succ_mul]; omega,
      hold h _ _ _ gt,ih]

def Distinct (y z : Row) (r : Int) (n : Nat) := ∃ i : Int, r-↑n<i ∧ i≤r ∧ y i≠z i

/-- A payload difference cannot be lost inside the active window,
including between visits. -/
theorem Distinct.later (a : Upper r y z) (d : Distinct y z r n) (u : Nat) :
    Distinct (moving y u) (moving z u) r n := by
  obtain ⟨i,lo,_,e⟩ := d
  obtain ⟨j,b⟩ := exists_rightmost (fun c => e (congrFun c _)) a
  have k : i≤j := Int.le_of_not_gt (fun gt => e (b.2 _ gt))
  exact ⟨j,by omega,Int.le_of_not_gt (fun gt => b.1 (a _ gt)),(b.after u).1⟩

end Rule30.Quick.Seven.Library.Seal
