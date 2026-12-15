import Rule30.DoubleRelaySignedBranch

/-!
Two-counter source semantics. At an X test, both exits may independently
request INC Y, DECJZ Y or an immediate return. All control bits and both
results are read from the same physical observations.
-/
namespace Rule30.Two.SignedRelay
open Routing.Op

def start (r : Branch) (a k b l : Nat) (y : Row) : Row := fun j =>
  if j<0 then layout r a k b l y j
  else if j<6 then Move.down.code.testBit j.toNat else false

def response (x : Row) (l b : Nat) (m : Move) (y : Row) :=
  amount read x l=b ∧ output x l=m.action b ∧ failure x l=m.rejected b ∧
    LeftEq (visit x l) y ∧ Signal (visit x l) (m.out b l)

theorem loaded (r : Branch) (a k b l : Nat) (y : Row) :
    LeftEq (start r a k b l y) (layout r a k b l y) ∧
    Signal (start r a k b l y) .down := by
  refine ⟨fun j hj => if_pos hj,?_⟩
  intro i hi
  rw [start,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

variable {a k b l : Nat}

theorem both (r : Branch) (y : Row) (fa : a<2^k) (fb : b+1<2^l) :
    let x := start r a k b l y
    let z := visit x k
    amount read x k=a ∧ output x k=a-1 ∧ z 1=decide (a=0) ∧
    response (route z) l b (r.choose (decide (a=0))) y ∧
    response (route (change z)) l b (r.choose (!decide (a=0))) y := by
  obtain ⟨h,s⟩ := loaded r a k b l y
  obtain ⟨o,u,v,t,w⟩ := dispatch h s fa
  exact ⟨o,u,v,t.natural (by omega) (fun _ => fb),w.natural (by omega) (fun _ => fb)⟩

/-- A positive test and its one-cell alternative give opposite
updates of one common binary value. -/
theorem directions (y : Row) (fa : a<2^k) (fb : b+1<2^l) :
    let z := visit (start ⟨.up,.down⟩ a k b l y) k
    amount read (route z) l=b ∧ amount read (route (change z)) l=b ∧
    output (route z) l=(if a=0 then b+1 else b-1) ∧
    output (route (change z)) l=(if a=0 then b-1 else b+1) := by
  obtain ⟨_,_,_,r,t⟩ := both ⟨.up,.down⟩ y fa fb
  refine ⟨r.1,t.1,?_,?_⟩
  · rw [r.2.1]
    by_cases e : a=0 <;> simp [Branch.choose,e,Move.action,Move.plus,Move.minus]
  rw [t.2.1]
  by_cases e : a=0 <;> simp [Branch.choose,e,Move.action,Move.plus,Move.minus]

structure Arm (Q : Type) where
  op : Move
  entry : Q
  done : Q
  empty : Q

variable {Q : Type}

def Arm.Valid (s : Arm Q) (p : Q → Instr Q) : Prop :=
  match s.op with
  | .down => p s.entry=.decY s.done s.empty
  | .stay => s.entry=s.done
  | .up => p s.entry=.incY s.done

def Arm.cost (s : Arm Q) := if s.op=.stay then 0 else 1
def Arm.exit (s : Arm Q) (reject : Bool) := if reject then s.empty else s.done

def decode (left right : Arm Q) (k l : Nat) (x : Row) : Config Q :=
  let z := visit x k
  let u := route z
  let s := if z 1 then left else right
  ⟨s.exit (failure u l),output x k,output u l⟩

private theorem armStep (p : Q → Instr Q) (s : Arm Q) (v : s.Valid p) (a b : Nat) :
    iterateSource (Two.step p) (⟨s.entry,a,b⟩ : Config Q) s.cost=
      ⟨s.exit (s.op.rejected b),a,s.op.action b⟩ := by
  obtain ⟨m,e,n,z⟩ := s
  cases m <;> by_cases u : b=0 <;>
    simp [Arm.Valid,Arm.cost,Arm.exit,Move.rejected,Move.action,Move.plus,Move.minus,
      iterateSource,Two.step,u] at v ⊢ <;> simp [v,u]

theorem source (p : Q → Instr Q) (entry : Q) (left right : Arm Q)
    (head : p entry=.decX right.entry left.entry)
    (yes : left.Valid p) (no : right.Valid p) (y : Row)
    (fa : a<2^k) (fb : b+1<2^l) :
    decode left right k l (start ⟨left.op,right.op⟩ a k b l y)=
      iterateSource (Two.step p) (⟨entry,a,b⟩ : Config Q)
        ((if a=0 then left else right).cost+1) := by
  obtain ⟨_,o,e,t,_⟩ := both ⟨left.op,right.op⟩ y fa fb
  unfold decode
  dsimp only
  rw [o,e,t.2.1,t.2.2.1]
  by_cases c : a=0
  · have f : Two.step p ⟨entry,a,b⟩=⟨left.entry,a-1,b⟩ := by simp [Two.step,head,c]
    simp only [c,decide_true,if_true,Branch.choose] at *
    rw [iterateSource,f,armStep p left yes]
  have f : Two.step p ⟨entry,a,b⟩=⟨right.entry,a-1,b⟩ := by simp [Two.step,head,c]
  simp only [c,decide_false,Bool.false_eq_true,if_false,Branch.choose]
  rw [iterateSource,f,armStep p right no]

end Rule30.Two.SignedRelay
